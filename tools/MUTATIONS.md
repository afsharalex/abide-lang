# Mutation campaigns

Run mutation tests separately from the ordinary build/test recipes:

```sh
just mutants                         # List lanes; does not run a campaign
just mutants --dry-run core          # Inspect a group, including its baseline
just mutants core                    # Run the baseline and core mutation lanes
just mutants syntax-core-shard 2     # Run one shard (numbered from 1)
```

The standalone entry point works from any directory and does not require Just:

```sh
python3 /path/to/abide-lang/tools/run_mutations.py --list
python3 /path/to/abide-lang/tools/run_mutations.py --dry-run --json core
```

Old Just lane names map by removing `check-lang-mutants-`: for example,
`just check-lang-mutants-core` becomes `just mutants core`. The standalone
runner also accepts the full old name. Existing Make targets are unchanged.

Groups and shards execute serially and stop on the first failing command,
preserving its exit status. The existing timeout supervisor still handles each
command. Cargo mutation workers, build jobs, native build jobs and test threads
retain their existing defaults of one. `CARGO_HOME` and `CARGO_TARGET_DIR` are
inherited, so the shared cache remains usable.

The [catalog](mutation_lanes.json) holds all lane filters, argument groups,
shard counts and environment defaults. Existing `ABIDE_MUTANTS_*` overrides
are retained, including:

```sh
ABIDE_MUTANTS_OUTPUT_DIR="/tmp/mutation results" just mutants core
ABIDE_MUTANTS_TIMEOUT_SECS=1800 just mutants core-arith
```

Overrides are literal argument values, never shell commands. Relative output
directories are resolved from the language repository root.

This extraction preserves existing mutation scope and baseline policy. Some
focused lanes use `--in-place --baseline skip`; run their corresponding baseline
first, or select a group that includes it. A dry run does not establish baseline
success or mutation coverage. The retired broad pure/scene shard still prints
its migration notice rather than launching a campaign.

To maintain a lane, edit its catalog entry and preview the resulting arguments.
The runner expands named argument groups and environment values without invoking
a shell. Run its lightweight orchestration checks with:

```sh
python3 -m unittest discover -s tools -p test_run_mutations.py -v
```

These checks use fake commands; they do not compile Rust or run mutations.
