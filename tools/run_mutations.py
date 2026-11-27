#!/usr/bin/env python3
"""Run a named mutation campaign, serially, from any working directory.

The catalog preserves the existing filters, baselines and resource settings.
Commands are argument vectors: environment overrides never become shell code.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CATALOG = Path(__file__).with_name("mutation_lanes.json")
VARIABLE = re.compile(r"\$\{([A-Za-z_][A-Za-z_0-9]*)\}")
LEGACY_PREFIX = "check-lang-mutants-"


def expand(value: str, settings: dict[str, str]) -> str:
    # One substitution pass keeps literal dollar signs in overrides intact.
    return VARIABLE.sub(lambda match: settings[match[1]], value)


def plan(lanes: dict, name: str, shard: str | None, settings: dict[str, str],
         arguments: dict[str, list[str]],
         parents: tuple[str, ...] = ()) -> list[dict]:
    if name not in lanes:
        raise ValueError(f"Unknown mutation lane: {name}; use --list")
    if name in parents:
        raise ValueError(f"Cyclic mutation group: {' -> '.join((*parents, name))}")
    lane = lanes[name]
    settings = dict(settings)
    if "shards" in lane:
        if shard is None or not shard.isdecimal() or not 1 <= int(shard) <= lane["shards"]:
            raise ValueError(f"{name} requires a shard from 1 to {lane['shards']}")
        settings.update(shard=str(int(shard)), shard_index=str(int(shard) - 1))
    elif shard is not None:
        raise ValueError(f"{name} does not take a shard")
    commands = []
    for step in lane["steps"]:
        if "lane" in step:
            commands.extend(plan(
                lanes, expand(step["lane"], settings),
                expand(step["shard"], settings) if "shard" in step else None,
                settings, arguments, (*parents, name),
            ))
        elif "argv" in step:
            argv = []
            for arg in step["argv"]:
                group = arguments[arg["args"]] if isinstance(arg, dict) else [arg]
                argv.extend(expand(value, settings) for value in group)
            commands.append({"argv": argv})
        else:
            commands.append({"message": step["message"]})
    return commands


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Examples: core; syntax-core-shard 2; --dry-run wnby. "
               "ABIDE_MUTANTS_* environment overrides are documented in mutation_lanes.json.",
    )
    parser.add_argument("lane", nargs="?", help="lane or campaign group (use --list)")
    parser.add_argument("shard", nargs="?", help="one-based shard number")
    parser.add_argument("--list", action="store_true", help="list all lanes without running tests")
    parser.add_argument("--dry-run", action="store_true", help="print the complete command plan")
    parser.add_argument("--json", action="store_true", help="print dry-run argument vectors as JSON")
    args = parser.parse_args()
    if args.json and not args.dry_run:
        parser.error("--json requires --dry-run")
    catalog = json.loads(CATALOG.read_text())
    lanes = catalog["lanes"]
    if args.list or args.lane is None:
        print("Mutation lanes (groups run serially; select a focused lane for iteration):")
        for name, lane in lanes.items():
            suffix = f" <shard: 1..{lane['shards']}>" if "shards" in lane else ""
            print(f"  {name}{suffix}")
        return 0
    settings = {key: os.environ.get(key, default) for key, default in catalog["defaults"].items()}
    try:
        steps = plan(lanes, args.lane.removeprefix(LEGACY_PREFIX), args.shard, settings,
                     catalog["arguments"])
    except (ValueError, KeyError) as error:
        parser.error(str(error))
    if args.json:
        print(json.dumps([s["argv"] for s in steps if "argv" in s], indent=2))
        for step in steps:
            if "message" in step:
                print(step["message"], file=sys.stderr)
        return 0
    for step in steps:
        if "message" in step:
            print(step["message"])
            continue
        argv = step["argv"]
        print(shlex.join(argv), flush=True)
        if not args.dry_run:
            try:
                result = subprocess.run(argv, cwd=ROOT, check=False)
            except OSError as error:
                print(f"Could not start mutation command: {error}", file=sys.stderr)
                return 1
            if result.returncode:
                return result.returncode if result.returncode > 0 else 128 - result.returncode
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
