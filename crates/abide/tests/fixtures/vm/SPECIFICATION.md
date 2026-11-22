# VM specification for an implementation handoff

Give an implementer this document, `cases.json`, and one formal artifact from the
comparison. The artifact is the precise reference; tests provide examples, not
an arbitrary-input equivalence proof.

## Abstract API and observations

`Instruction = Push(integer) | Add | Sub | Pop | Halt | PrintTop`.
`VM = { pc: natural, stack: sequence<integer>, program: sequence<Instruction> }`.
The stack is displayed bottom-to-top. `program` is preserved by every operation.
The mathematical domain uses unbounded signed integers.

* `init(code)` returns `{pc: 0, stack: [], program: code}`.
* `reset(vm)` returns the same program with `pc = 0` and `stack = []`.
* `run(vm)` returns `{ok, pc, stack, output}` and preserves the program.
  `output` is the chronological sequence of values printed during this invocation.
  Each invocation starts with an empty output trace, even when resuming a VM.

No bytecode encoding, collection layout, or host language exception mechanism
is prescribed. A concrete implementation must define its representation map.
For example, Iris stores the stack and output in reverse order internally;
reversing each recovers these public observations.

## Single-step semantics

At or beyond the end of the program, return success without changing the state.
Otherwise inspect the instruction at the **zero-based** `pc`:

| Instruction | Required stack | Effect | Continue? |
| --- | --- | --- | --- |
| `Push(n)` | Any | Append `n` to stack | Yes |
| `Add` | At least two values | Replace suffix `[lhs, rhs]` with `[lhs + rhs]` | Yes |
| `Sub` | At least two values | Replace suffix `[lhs, rhs]` with `[lhs - rhs]` | Yes |
| `Pop` | At least one value | Remove the last value | Yes |
| `PrintTop` | At least one value | Append the last value to output; preserve stack | Yes |
| `Halt` | Any | Return success; preserve stack and `pc` | No |

An unmet stack requirement returns `ok = false`, preserving the current stack,
`pc`, and previously emitted output. A continuing instruction increments `pc`
by exactly one. No instruction changes the program. There are no jumps, so each
continuing step reduces the remaining instruction count. Running a halted state
again succeeds without advancing it or producing new output.

Output events are specified, but wall-clock timing is not. The executable
reference versions render buffered events after running. If an implementation
must interleave externally visible IO with execution, that is an additional
refinement obligation involving its event trace.

## What an LLM-generated implementation must demonstrate

For every permitted input, after mapping concrete data into the abstract model,
its result must equal the formal `run` result: status, cursor, stack, output,
and preserved program. Each concrete reset must implement the abstract reset.
An instruction-level simulation proof is one way to establish this relationship;
a direct whole-run proof is another.

Do not silently introduce overflow, capacity errors, or timeouts. Choose either:

1. A representation that implements mathematical integers and unbounded logical
   sequences, subject to the usual runtime resource limits; or
2. An explicit restricted domain, with a proof that all intermediate values and
   memory requirements fit the concrete representation.

The C/VST comparison chooses (2): 32-bit signed stack values, 32-bit unsigned
cursor/counts, and arrays of 256 cells. Its `admissible` predicate checks every
intermediate stack and output count. Merely checking the final result is
insufficient: an overflowing addition followed by `Pop` still violates the
contract. The supplied large-integer case is intentionally outside this domain.

The Frama-C/ACSL version uses the same signed-32-bit values and 256-cell
buffers, but checks representation failures dynamically and returns a distinct
`VM_LIMIT` result before changing the offending instruction's data or cursor.
That result extends the C API; it is not part of the unrestricted reference VM.
Its proved C-to-ACSL refinement includes this extension. Agreement with the
mathematical VM is intended for executions whose intermediate values and live
lengths fit. Reset also clears its explicit output/status bookkeeping.

ACL2 uses unbounded integers and certifies the complete result of a tail-recursive
runner against its reference model. Its recognizer `vm-state-p` describes the
intended input domain. ACL2's total logical definitions also assign meanings to
malformed values; these do not expand the shared API. Raw Lisp guard verification
is a separate obligation and is not included in this example.

Alloy 6's finite scopes, integer bitwidth, and lasso horizon are analysis bounds,
not proposed restrictions on the abstract VM. Its runner rejects arithmetic
overflow. LTL termination checks assume fair execution; without fairness the
model admits infinite idle traces. Client reset/resume behavior is modeled
separately and has no unconditional termination promise. TLC checks the explicitly
supplied finite program families. Neither bounded check establishes
arbitrary-program implementation correctness.

## Fixtures

`cases.json` has 19 run cases plus two reset scenarios, one with replay.
It includes the original demo, every underflow, negative arithmetic, prefix
preservation, output before failure, resume, halt replay, a cursor beyond the
program end, and an integer larger than 64 bits. The native Lean and Iris test
files are generated with `python3 tools/generate-tests.py`; the WhyML and C
runners read this JSON directly. The ACL2 checker generates and certifies a book
of 22 closed fixture theorems from this file; Frama-C runs the applicable C cases
and additional representation-boundary tests.
