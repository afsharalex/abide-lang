"""Exercise mutation orchestration without compiling or mutating Rust."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "tools/run_mutations.py"


class MutationRunnerTests(unittest.TestCase):
    def invoke(self, *args, env=None, cwd=None):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args], env=env, cwd=cwd,
            capture_output=True, text=True, timeout=15,
        )

    def test_default_recipe_list_keeps_mutation_campaigns_out(self):
        result = subprocess.run(
            ["just", "--justfile", str(ROOT / "justfile"), "--list"],
            capture_output=True, text=True, check=True,
        )
        self.assertNotIn("check-lang-mutants-", result.stdout)
        self.assertIn("mutants", result.stdout)

    def test_shards_are_complete_ordered_and_one_based_at_the_cli(self):
        result = self.invoke("--dry-run", "--json", "cli-project-targets")
        self.assertEqual(result.returncode, 0, result.stderr)
        commands = json.loads(result.stdout)
        self.assertEqual(len(commands), 32)
        self.assertEqual(
            [c[c.index("--shard") + 1] for c in commands],
            [f"{i}/32" for i in range(32)],
        )
        direct = self.invoke("--dry-run", "--json", "cli-project-targets-shard", "32")
        self.assertEqual(json.loads(direct.stdout), [commands[-1]])
        for shard in ("0", "33", "-1", "oops"):
            invalid = self.invoke("--dry-run", "cli-project-targets-shard", shard)
            self.assertNotEqual(invalid.returncode, 0)
            self.assertEqual(invalid.stdout, "")

    def test_overrides_are_literal_arguments_and_work_outside_repository(self):
        output = "/tmp/mutations with spaces/$(do-not-run)"
        result = self.invoke(
            "--dry-run", "--json", "core-arith", cwd="/tmp",
            env=dict(os.environ, ABIDE_MUTANTS_OUTPUT_DIR=output, ABIDE_MUTANTS_JOBS="2"),
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        command, = json.loads(result.stdout)
        self.assertEqual(command[command.index("--output") + 1], output + "/mutants.out.core-arith")
        self.assertEqual(command[command.index("--jobs") + 1], "2")

    def test_baseline_failure_stops_before_mutation_and_preserves_exit_code(self):
        with tempfile.TemporaryDirectory() as tmp:
            fake = Path(tmp) / "python3"
            log = Path(tmp) / "calls.jsonl"
            fake.write_text(
                f"#!{sys.executable}\n"
                "import json, os, sys\n"
                "with open(os.environ['MUTATION_CALLS'], 'a') as f:\n"
                "    f.write(json.dumps({'argv': sys.argv[1:], 'cwd': os.getcwd()}) + '\\n')\n"
                "sys.exit(17)\n"
            )
            fake.chmod(0o755)
            result = self.invoke("core", cwd=tmp, env=dict(
                os.environ, PATH=f"{tmp}:{os.environ['PATH']}", MUTATION_CALLS=str(log),
            ))
            self.assertEqual(result.returncode, 17, result.stderr)
            calls = [json.loads(line) for line in log.read_text().splitlines()]
            self.assertEqual(len(calls), 1)
            self.assertIn("test", calls[0]["argv"])
            self.assertNotIn("mutants", calls[0]["argv"])
            self.assertEqual(calls[0]["cwd"], str(ROOT))

    def test_catalog_lists_every_lane_without_starting_a_campaign(self):
        result = self.invoke()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("core-baseline", result.stdout)
        self.assertIn("wnby-verify-harness-shard", result.stdout)

    def test_just_passes_arguments_to_standalone_runner(self):
        direct = self.invoke("--dry-run", "--json", "core-arith")
        delegated = subprocess.run(
            ["just", "--justfile", str(ROOT / "justfile"),
             "mutants", "--dry-run", "--json", "core-arith"],
            capture_output=True, text=True, timeout=15,
        )
        self.assertEqual(delegated.returncode, 0, delegated.stderr)
        self.assertEqual(json.loads(delegated.stdout), json.loads(direct.stdout))

    def test_every_catalog_lane_resolves_and_legacy_names_still_work(self):
        import run_mutations
        catalog = json.loads((ROOT / "tools/mutation_lanes.json").read_text())
        for name, lane in catalog["lanes"].items():
            with self.subTest(lane=name):
                shards = range(1, lane["shards"] + 1) if "shards" in lane else [None]
                for shard in shards:
                    steps = run_mutations.plan(
                        catalog["lanes"], name, str(shard) if shard else None,
                        catalog["defaults"], catalog["arguments"],
                    )
                    self.assertTrue(steps)
        legacy = self.invoke("--dry-run", "--json", "check-lang-mutants-core")
        normal = self.invoke("--dry-run", "--json", "core")
        self.assertEqual(legacy.returncode, 0, legacy.stderr)
        self.assertEqual(legacy.stdout, normal.stdout)


if __name__ == "__main__":
    unittest.main()
