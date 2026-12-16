# Fixed-width bitvectors

Use `bv<4>` for a four-bit register. Its patterns range from 0 through 15.
A width is a positive integer literal. The implementation accepts 1 through
65535, including nonstandard widths such as 12 or 24. A type alias retains
the same width and arithmetic.

```abide
type Serial = bv<4>;

fn next_pair(n: Serial): Serial
  requires n == 15
  ensures result == 0
{ (n + 1) / 2 }
```

The addition produces zero **before** division. With a mathematical
`int { 0 <= $ and $ < 16 }` parameter the same addition would produce 16
and the quotient would be 8. Choose a refinement to restrict input values
while retaining mathematical operations.

## Reading words

| Expression | Meaning | With `x` a four-bit word holding 10 |
| --- | --- | --- |
| `unsigned(x)` | Mathematical integer in [0, 2^N) | 10 |
| `signed(x)` | Two's-complement mathematical integer | −6 |
| `x + 7`, `x - 11`, `x * 2`, `-x` | Low N bits of each operation | 1, 15, 4, 6 |
| `x / 3`, `x % 3` | Unsigned quotient and remainder, divisor must be nonzero | 3, 1 |
| `x == 10`, `x > 7` | Pattern equality and unsigned ordering | true, true |
| `bit_and(x, 12)`, `bit_or(x, 12)`, `bit_xor(x, 12)`, `bit_not(x)` | Bitwise operations | 8, 14, 6, 5 |
| `shl(x, 1)`, `shr(x, 1)` | Left and right shift with zero fill | 4, 5 |
| `ashr(x, 1)` | Right shift with sign fill, returns a word | 13 |
| `rotl(x, 1)`, `rotr(x, 1)` | Rotate bits within the word | 5, 5 |

For a signed comparison write `signed(x) < 0`. Projecting a word leaves
its stored bits unchanged. An integer literal used directly as an operand
of a word or as its initial value must fit the width. For example, `x + 16`
is ill-typed for a four-bit word. Two integer literals alone still perform
mathematical arithmetic. Arithmetic between different widths or between a
word and an `int` variable requires an explicit choice of domain. Project
both operands to integers if mathematical arithmetic is intended.

## Constructing and resizing words

When an input must fit, use `bv<N>(n)`. Its argument is a mathematical
integer. The verifier checks `0 <= n and n < 2^N` wherever the call is
evaluated. A precondition, command guard or conditional branch can
establish that bound. If discarding high bits is intended, use
`truncate<N>(n)`.

```abide
fn checked(n: int): bv<8>
  requires 0 <= n and n < 256
  ensures unsigned(result) == n
{ bv<8>(n) }

fn low_byte(n: int): bv<8>
  ensures unsigned(result) == n % 256
{ truncate<8>(n) }
```

| Expression | Result |
| --- | --- |
| `bv<8>(255)` | Eight bits set |
| `bv<8>(256)` or `bv<8>(-1)` | Failed fit obligation when reached |
| `truncate<8>(256)`, `truncate<8>(-1)` | 0 and 255 |
| `truncate<8>(bv<16>(4660))` | 52, the low byte of 0x1234 |
| `zero_extend<16>(bv<8>(255))` | 255, preserving the unsigned value |
| `sign_extend<16>(bv<8>(255))` | 65535, preserving the signed value −1 |

For word inputs, truncation requires a strictly smaller destination.
Both extensions require a strictly larger one. To test whether a word
fits a smaller unsigned representation without loss, project it first,
for example `bv<8>(unsigned(x))`.

An invalid conversion cannot serve as a successful verification or a
scene witness. A failed domain check can report the offending input.
That diagnostic concerns the conversion itself. A counterexample to a
system assertion requires a valid execution. Simulation stops if it
evaluates an out-of-range constructor.

The [wire example](../examples/bitvectors/wire.ab) assembles two bytes
in either order, proves both round trips for every 16-bit instruction,
and decodes an opcode and a signed displacement. Byte order belongs to
the encoding function. A word itself has no byte order.

Run `abide verify examples/bitvectors/wire.ab --solver cvc5` or select
`--solver z3`. The report covers eight functions. Four declare explicit
postconditions for round trips, a known byte pair, a signed displacement
and an opcode.

## Scope and limits

* Shift and rotate counts are integer literals from 0 through the width.
  At the width, logical shifts yield zero, arithmetic right shift copies
  the sign bit throughout, and rotations leave the word unchanged.
* Binary bitwise operations currently support widths up to 256. These
  operations expand into a sum of bits. The verifier uses exact integers
  with range constraints and modular reductions. Symbolic masks and wide
  nonlinear arithmetic can be expensive.
* Width changes are always explicit. The four conversion forms require
  literal widths. Ordinary calls such as `signed(x)` resolve as built-ins
  in the absence of a local declaration of the same name.
* A property can require a proof of fit from the local expression guard
  alone. If state reachability would be needed, this check can be
  inconclusive. No failing execution is inferred from that outcome.

Try the [packet example](../examples/bitvectors/packet.ab) from the repository root.

```sh
abide verify examples/bitvectors/packet.ab --bounded-only --solver z3
abide verify examples/bitvectors/packet.ab --bounded-only --solver cvc5
```

The function contracts apply to every allowed input. The scene exhibits
one rollover. The bounded assertion only covers the first two steps.
See [executable checks](../crates/abide/tests/bitvectors.rs) for a deliberately
false invariant and its replay, and a simulation covering all pairs of
four-bit values.
