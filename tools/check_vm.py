#!/usr/bin/env python3
"""Collect actual Abide verdicts, including unsupported VM checks.

Exit nonzero while any requested VM obligation or fixture remains unverified.
No expected-failure rewriting and no inference from human terminal formatting.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / 'crates/abide/tests/fixtures/vm'
BUILD = Path(os.environ.get('VM_REPORT_DIR', ROOT / 'target/vm-conformance')).resolve()
BUILD.mkdir(parents=True, exist_ok=True)
SOURCE = ROOT
SOLVER = os.environ.get('VM_SOLVER', 'z3')
SOLVER_TIMEOUT = int(os.environ.get('VM_TIMEOUT', '5'))
if SOLVER_TIMEOUT <= 0:
    raise SystemExit('VM_TIMEOUT must be a positive number of seconds.')
ABIDE = os.environ.get('ABIDE') or shutil.which('abide') or str(ROOT / 'target/debug/abide')
if not Path(ABIDE).is_file():
    raise SystemExit('Set ABIDE to the built CLI; see README.md for the isolated build command.')

def command(name, args, timeout=30):
    output = BUILD / name
    output.mkdir(exist_ok=True)
    for old in output.glob('*.json'):
        old.unlink()
    cmd = [ABIDE] + args
    if args[0] == 'verify': cmd += ['--solver', SOLVER, '--timeout', str(SOLVER_TIMEOUT), '--report', 'json', str(output)]
    with (output / 'command.log').open('w') as log:
        try:
            r = subprocess.run(cmd, cwd=HERE, stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
            status = r.returncode
        except subprocess.TimeoutExpired:
            status = 'wall_timeout'
    reports = [json.loads(p.read_text()) for p in output.glob('*.report.json')]
    reports += [json.loads(p.read_text()) for p in output.glob('verification-report.json')]
    results = [r for report in reports for r in report.get('results', [])]
    print(name, status, [(r.get('name'), r.get('kind')) for r in results], flush=True)
    return {'command': cmd, 'exit_code': status, 'reports': reports}

report = {
    'source_commit': subprocess.check_output(['git', '-C', str(SOURCE), 'rev-parse', 'HEAD'], text=True).strip(),
    'source_worktree_status': subprocess.check_output(['git', '-C', str(SOURCE), 'status', '--short'], text=True),
    'binary_sha256': hashlib.sha256(Path(ABIDE).read_bytes()).hexdigest(),
    'vm_sha256': hashlib.sha256((HERE / 'vm.ab').read_bytes()).hexdigest(),
    'checks': {},
}
report['checks']['contracts'] = command('contracts', ['verify', 'vm.ab'])
report['checks']['capabilities'] = command('capabilities', ['verify', 'capabilities.ab'])
report['checks']['state'] = command('state', ['verify', 'vm.ab', 'checks.ab', '--no-fn-verify'])

def number(n):
    # Preserve mathematical literals; a parser/runtime limit is a failing check.
    return str(n)
def seq(xs): return 'Seq(' + ', '.join(map(str, xs)) + ')'
def ints(xs): return seq([number(x) for x in xs])
def expected(e):
    return (f'm.ok == {str(e["ok"]).lower()} and m.stopped and m.pc == {e["pc"]} '
            f'and m.stack == {ints(e["stack"][::-1])} and m.output == {ints(e["output"])}')

cases = json.loads((HERE / 'cases.json').read_text())
template = (HERE / 'vm.ab').read_text() + '''
// Scenes invoke system commands; this adapter exposes the entity client actions.
system Client(machines: Store<Machine>) {
  command reset() = { choose m: Machine where true { m.reset(); } }
  command resume() = { choose m: Machine where true { m.resume(); } }
}
'''
expected_verdicts = {
    'contracts': dict.fromkeys(('arithmetic', 'next_output', 'next_pc', 'push_value',
                                'next_stack', 'remaining_steps'), 'fn_contract_proved'),
    'capabilities': {'count_to': 'fn_contract_proved', 'countdown': 'fn_contract_proved',
                     'addition_identity': 'proved', 'bounded_safety': 'checked'},
    'state': {'empty_run': 'proved', 'empty_termination': 'proved', 'empty_execution': 'scene_pass'},
}
expected_scenes = 0
for c in cases['cases'] + cases['resetCases']:
    p = seq(['@' + x['op'] for x in c['program']])
    values = ints([x.get('value', 0) for x in c['program']])
    i = c['initial']
    source = template.replace('code: Seq<Instruction> = Seq()', 'code: Seq<Instruction> = ' + p)
    source = source.replace('operands: Seq<int> = Seq()', 'operands: Seq<int> = ' + values)
    source = source.replace('pc: int = 0', f'pc: int = {i["pc"]}')
    source = source.replace('stack: Seq<int> = Seq()', 'stack: Seq<int> = ' + ints(i['stack'][::-1]))
    scenarios = []
    if c in cases['resetCases']:
        scenarios.append(('reset', ['client.reset()'], f'm.pc == 0 and m.stack == Seq() and m.code == {p} and m.operands == {values}'))
        if 'runExpected' in c:
            e = c['runExpected']
            scenarios.append(('replay', ['client.reset()'] + ['runner.tick()'] * (e['pc'] + 1), expected(e)))
    else:
        e = c['expected']
        scenarios.append(('run', ['runner.tick()'] * (e['pc'] - i['pc'] + 1), expected(e)))
    expected_verdicts[c['name']] = {f"fixture_{c['name']}_{label}": 'scene_pass' for label, _, _ in scenarios}
    for label, actions, assertion in scenarios:
        expected_scenes += 1
        calls = '\n    '.join(f'let action_{index} = {action};' for index, action in enumerate(actions))
        if len(actions) > 1:
            calls += '\n    assume ' + ' -> '.join(f'action_{index}' for index in range(len(actions))) + ';'
        source += f'''\nscene fixture_{c['name']}_{label} {{
  given {{
    store machines: Machine[1];
    let runner = Runner {{ machines: machines }};
    let client = Client {{ machines: machines }};
    let m = one Machine in machines;
  }}
  when {{ {calls} }}
  then {{ assert {assertion}; }}
}}
'''
    path = BUILD / ('fixture_' + c['name'] + '.ab')
    path.write_text(source)
    report['checks'][c['name']] = command('fixture_' + c['name'], ['verify', str(path), '--no-fn-verify'])

repros = {
    'sequence-simulation': ['run', 'repros/sequence-simulation.ab', '--steps', '1'],
    'large-literal': ['elaborate', 'repros/large-literal.ab'],
    'struct-expression': ['elaborate', 'repros/struct-expression.ab'],
    'nested-assignment': ['elaborate', 'repros/nested-assignment.ab'],
    'symbolic-tail': ['verify', 'repros/symbolic-tail.ab'],
}
report['repros'] = {name: command(name, args) for name, args in repros.items()}
def results(check):
    return [result for item in check['reports'] for result in item.get('results', [])]

def exact_verdicts(row, wanted):
    observed = results(row)
    return (row['exit_code'] == 0 and len(row['reports']) == 1
            and not row['reports'][0].get('diagnostics')
            and row['reports'][0].get('summary', {}).get('failure_count', 0) == 0
            and row['reports'][0].get('summary', {}).get('diagnostic_count', 0) == 0
            and len(observed) == len(wanted)
            and {item['name']: item['kind'] for item in observed} == wanted)


fixture_results = [r for case in cases['cases'] + cases['resetCases'] for r in results(report['checks'][case['name']])]
report['expected_fixture_count'] = expected_scenes
report['passed_fixture_count'] = sum(r['kind'] == 'scene_pass' for r in fixture_results)
report['regression_gate_passed'] = (
    expected_scenes == 22
    and all(exact_verdicts(report['checks'][name], wanted) for name, wanted in expected_verdicts.items())
    and all(row['exit_code'] == 0 for row in report['repros'].values())
    and exact_verdicts(report['repros']['symbolic-tail'], {'drop': 'fn_contract_proved'})
)
# This is a regression gate. General run refinement and comparative temporal
# guarantees require their own proof/model-checking evidence, not fixture SAT.
(BUILD / 'verification.json').write_text(json.dumps(report, indent=2) + '\n')
raise SystemExit(0 if report['regression_gate_passed'] else 1)
