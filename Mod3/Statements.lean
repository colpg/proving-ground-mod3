import Mod3.Defs

/-!
# One named statement per problem

Written by the maintainer's generator. `HasSize n f s` says that some circuit of at most `s` gates computes
`f` on `n` inputs, and `mod3 r` is "the number of true inputs leaves remainder `r` on division by 3".
-/

open Mod3

/-- A circuit of at most 3 gates decides whether the number of true inputs, among 3, is a multiple of 3. -/
abbrev Mod3.up_3_0.Statement : Prop :=
  HasSize 3 (mod3 0) 3

/-- A circuit of at most 4 gates decides whether the number of true inputs, among 3, is 1 more than a multiple of 3. -/
abbrev Mod3.up_3_1.Statement : Prop :=
  HasSize 3 (mod3 1) 4

/-- A circuit of at most 4 gates decides whether the number of true inputs, among 3, is 2 more than a multiple of 3. -/
abbrev Mod3.up_3_2.Statement : Prop :=
  HasSize 3 (mod3 2) 4

/-- A circuit of at most 7 gates decides whether the number of true inputs, among 4, is a multiple of 3. -/
abbrev Mod3.up_4_0.Statement : Prop :=
  HasSize 4 (mod3 0) 7

/-- A circuit of at most 7 gates decides whether the number of true inputs, among 4, is 1 more than a multiple of 3. -/
abbrev Mod3.up_4_1.Statement : Prop :=
  HasSize 4 (mod3 1) 7

/-- A circuit of at most 6 gates decides whether the number of true inputs, among 4, is 2 more than a multiple of 3. -/
abbrev Mod3.up_4_2.Statement : Prop :=
  HasSize 4 (mod3 2) 6

/-- A circuit of at most 10 gates decides whether the number of true inputs, among 5, is a multiple of 3. -/
abbrev Mod3.up_5_0.Statement : Prop :=
  HasSize 5 (mod3 0) 10

/-- A circuit of at most 9 gates decides whether the number of true inputs, among 5, is 1 more than a multiple of 3. -/
abbrev Mod3.up_5_1.Statement : Prop :=
  HasSize 5 (mod3 1) 9

/-- A circuit of at most 10 gates decides whether the number of true inputs, among 5, is 2 more than a multiple of 3. -/
abbrev Mod3.up_5_2.Statement : Prop :=
  HasSize 5 (mod3 2) 10

/-- A circuit of at most 12 gates decides whether the number of true inputs, among 6, is a multiple of 3. -/
abbrev Mod3.up_6_0.Statement : Prop :=
  HasSize 6 (mod3 0) 12

/-- A circuit of at most 13 gates decides whether the number of true inputs, among 6, is 1 more than a multiple of 3. -/
abbrev Mod3.up_6_1.Statement : Prop :=
  HasSize 6 (mod3 1) 13

/-- A circuit of at most 13 gates decides whether the number of true inputs, among 6, is 2 more than a multiple of 3. -/
abbrev Mod3.up_6_2.Statement : Prop :=
  HasSize 6 (mod3 2) 13

/-- A circuit of at most 16 gates decides whether the number of true inputs, among 7, is a multiple of 3. -/
abbrev Mod3.up_7_0.Statement : Prop :=
  HasSize 7 (mod3 0) 16

/-- A circuit of at most 16 gates decides whether the number of true inputs, among 7, is 1 more than a multiple of 3. -/
abbrev Mod3.up_7_1.Statement : Prop :=
  HasSize 7 (mod3 1) 16

/-- A circuit of at most 15 gates decides whether the number of true inputs, among 7, is 2 more than a multiple of 3. -/
abbrev Mod3.up_7_2.Statement : Prop :=
  HasSize 7 (mod3 2) 15

/-- One input fewer costs at least two gates fewer: from a circuit for remainder `r` on `n + 1` inputs with at
most `s + 2` gates, fixing one input gives circuits with at most `s` gates on `n` inputs, both for remainder
`r` (the input fixed to false) and for remainder `r - 1` (fixed to true). -/
abbrev Mod3.step.Statement : Prop :=
  ∀ n r s : Nat, 2 ≤ n → r < 3 → HasSize (n + 1) (mod3 r) (s + 2) →
      HasSize n (mod3 r) s ∧ HasSize n (mod3 ((r + 2) % 3)) s

/-- Negating every input costs no gate: a circuit for remainder `r` on `n` inputs gives one of the same size
for remainder `n - r`. (With one input the statement would be false, hence `2 ≤ n`.) -/
abbrev Mod3.dual.Statement : Prop :=
  ∀ n r s : Nat, 2 ≤ n → r < 3 → HasSize n (mod3 r) s →
      HasSize n (mod3 ((n + 2 * r) % 3)) s

/-- No circuit of at most 2 gates decides whether the number of true inputs, among 3, is a multiple of 3. -/
abbrev Mod3.low_3_0.Statement : Prop :=
  ¬ HasSize 3 (mod3 0) 2

/-- No circuit of at most 3 gates decides whether the number of true inputs, among 3, is 1 more than a multiple of 3. -/
abbrev Mod3.low_3_1.Statement : Prop :=
  ¬ HasSize 3 (mod3 1) 3

/-- No circuit of at most 3 gates decides whether the number of true inputs, among 3, is 2 more than a multiple of 3. -/
abbrev Mod3.low_3_2.Statement : Prop :=
  ¬ HasSize 3 (mod3 2) 3

/-- No circuit of at most 6 gates decides whether the number of true inputs, among 4, is a multiple of 3. -/
abbrev Mod3.low_4_0.Statement : Prop :=
  ¬ HasSize 4 (mod3 0) 6

/-- No circuit of at most 6 gates decides whether the number of true inputs, among 4, is 1 more than a multiple of 3. -/
abbrev Mod3.low_4_1.Statement : Prop :=
  ¬ HasSize 4 (mod3 1) 6

/-- No circuit of at most 5 gates decides whether the number of true inputs, among 4, is 2 more than a multiple of 3. -/
abbrev Mod3.low_4_2.Statement : Prop :=
  ¬ HasSize 4 (mod3 2) 5

/-- No circuit of at most 9 gates decides whether the number of true inputs, among 5, is a multiple of 3. -/
abbrev Mod3.low_5_0.Statement : Prop :=
  ¬ HasSize 5 (mod3 0) 9

/-- No circuit of at most 8 gates decides whether the number of true inputs, among 5, is 1 more than a multiple of 3. -/
abbrev Mod3.low_5_1.Statement : Prop :=
  ¬ HasSize 5 (mod3 1) 8

/-- No circuit of at most 9 gates decides whether the number of true inputs, among 5, is 2 more than a multiple of 3. -/
abbrev Mod3.low_5_2.Statement : Prop :=
  ¬ HasSize 5 (mod3 2) 9

/-- No circuit of at most 11 gates decides whether the number of true inputs, among 6, is a multiple of 3. -/
abbrev Mod3.low_6_0.Statement : Prop :=
  ¬ HasSize 6 (mod3 0) 11

/-- No circuit of at most 12 gates decides whether the number of true inputs, among 6, is 1 more than a multiple of 3. -/
abbrev Mod3.low_6_1.Statement : Prop :=
  ¬ HasSize 6 (mod3 1) 12

/-- No circuit of at most 12 gates decides whether the number of true inputs, among 6, is 2 more than a multiple of 3. -/
abbrev Mod3.low_6_2.Statement : Prop :=
  ¬ HasSize 6 (mod3 2) 12

/-- No circuit of at most 15 gates decides whether the number of true inputs, among 7, is a multiple of 3. -/
abbrev Mod3.low_7_0.Statement : Prop :=
  ¬ HasSize 7 (mod3 0) 15

/-- No circuit of at most 15 gates decides whether the number of true inputs, among 7, is 1 more than a multiple of 3. -/
abbrev Mod3.low_7_1.Statement : Prop :=
  ¬ HasSize 7 (mod3 1) 15

/-- No circuit of at most 14 gates decides whether the number of true inputs, among 7, is 2 more than a multiple of 3. -/
abbrev Mod3.low_7_2.Statement : Prop :=
  ¬ HasSize 7 (mod3 2) 14

/-- No circuit of at most 14 gates decides whether the number of true inputs, among 7, is a multiple of 3: halfway to Knuth's conjecture for this case. -/
abbrev Mod3.mid_7_0.Statement : Prop :=
  ¬ HasSize 7 (mod3 0) 14

/-- No circuit of at most 14 gates decides whether the number of true inputs, among 7, is 1 more than a multiple of 3: halfway to Knuth's conjecture for this case. -/
abbrev Mod3.mid_7_1.Statement : Prop :=
  ¬ HasSize 7 (mod3 1) 14

/-- Deciding whether the number of true inputs, among 3, is a multiple of 3 takes exactly 3 gates. -/
abbrev Mod3.exact_3_0.Statement : Prop :=
  HasSize 3 (mod3 0) 3 ∧ ¬ HasSize 3 (mod3 0) 2

/-- Deciding whether the number of true inputs, among 3, is 1 more than a multiple of 3 takes exactly 4 gates. -/
abbrev Mod3.exact_3_1.Statement : Prop :=
  HasSize 3 (mod3 1) 4 ∧ ¬ HasSize 3 (mod3 1) 3

/-- Deciding whether the number of true inputs, among 3, is 2 more than a multiple of 3 takes exactly 4 gates. -/
abbrev Mod3.exact_3_2.Statement : Prop :=
  HasSize 3 (mod3 2) 4 ∧ ¬ HasSize 3 (mod3 2) 3

/-- Deciding whether the number of true inputs, among 4, is a multiple of 3 takes exactly 7 gates. -/
abbrev Mod3.exact_4_0.Statement : Prop :=
  HasSize 4 (mod3 0) 7 ∧ ¬ HasSize 4 (mod3 0) 6

/-- Deciding whether the number of true inputs, among 4, is 1 more than a multiple of 3 takes exactly 7 gates. -/
abbrev Mod3.exact_4_1.Statement : Prop :=
  HasSize 4 (mod3 1) 7 ∧ ¬ HasSize 4 (mod3 1) 6

/-- Deciding whether the number of true inputs, among 4, is 2 more than a multiple of 3 takes exactly 6 gates. -/
abbrev Mod3.exact_4_2.Statement : Prop :=
  HasSize 4 (mod3 2) 6 ∧ ¬ HasSize 4 (mod3 2) 5

/-- Deciding whether the number of true inputs, among 5, is a multiple of 3 takes exactly 10 gates. -/
abbrev Mod3.exact_5_0.Statement : Prop :=
  HasSize 5 (mod3 0) 10 ∧ ¬ HasSize 5 (mod3 0) 9

/-- Deciding whether the number of true inputs, among 5, is 1 more than a multiple of 3 takes exactly 9 gates. -/
abbrev Mod3.exact_5_1.Statement : Prop :=
  HasSize 5 (mod3 1) 9 ∧ ¬ HasSize 5 (mod3 1) 8

/-- Deciding whether the number of true inputs, among 5, is 2 more than a multiple of 3 takes exactly 10 gates. -/
abbrev Mod3.exact_5_2.Statement : Prop :=
  HasSize 5 (mod3 2) 10 ∧ ¬ HasSize 5 (mod3 2) 9

/-- Deciding whether the number of true inputs, among 6, is a multiple of 3 takes exactly 12 gates. -/
abbrev Mod3.exact_6_0.Statement : Prop :=
  HasSize 6 (mod3 0) 12 ∧ ¬ HasSize 6 (mod3 0) 11

/-- Deciding whether the number of true inputs, among 6, is 1 more than a multiple of 3 takes exactly 13 gates. -/
abbrev Mod3.exact_6_1.Statement : Prop :=
  HasSize 6 (mod3 1) 13 ∧ ¬ HasSize 6 (mod3 1) 12

/-- Deciding whether the number of true inputs, among 6, is 2 more than a multiple of 3 takes exactly 13 gates. -/
abbrev Mod3.exact_6_2.Statement : Prop :=
  HasSize 6 (mod3 2) 13 ∧ ¬ HasSize 6 (mod3 2) 12

/-- Deciding whether the number of true inputs, among 7, is a multiple of 3 takes exactly 16 gates. -/
abbrev Mod3.exact_7_0.Statement : Prop :=
  HasSize 7 (mod3 0) 16 ∧ ¬ HasSize 7 (mod3 0) 15

/-- Deciding whether the number of true inputs, among 7, is 1 more than a multiple of 3 takes exactly 16 gates. -/
abbrev Mod3.exact_7_1.Statement : Prop :=
  HasSize 7 (mod3 1) 16 ∧ ¬ HasSize 7 (mod3 1) 15

/-- Deciding whether the number of true inputs, among 7, is 2 more than a multiple of 3 takes exactly 15 gates. -/
abbrev Mod3.exact_7_2.Statement : Prop :=
  HasSize 7 (mod3 2) 15 ∧ ¬ HasSize 7 (mod3 2) 14

/-! ## A cut proposed by kardashev on 2026-12-02 (proposal 5512ee9a-4e75-48dd-986e-e8d56c0f8aef)

The library and the statements of the proposal, as proposed, each without its one import line. They stand inside a
`section`: both open the namespace `Mod3` at the left margin, and the section ends that where it ends.
The cut's library is kardashev's: the definitions of taps and of moves from the goal three-of-six (colpg/proving-ground-three-of-six at commit 2f7f59fcdd423a8d676b46fbdce36943415ed758, Apache License 2.0, by Reticuli), put into this goal's namespace over this goal's own gate type, and kardashev's list of 434 circuits of 7 gates.
-/

section
/- The Colony three-of-six gate and tap definitions, specialized to the original Mod3 gate
   type. The 434 packed seven-gate circuits below are the independently enumerated
   four-input base. Upstream source is Apache-2.0, colpg/proving-ground-three-of-six,
   commit 2f7f59fcdd423a8d676b46fbdce36943415ed758. -/
namespace Mod3
def sym (v : Nat) (x : List Bool) : Bool := v.testBit (ones x)
def atLeast (k : Nat) (x : List Bool) : Bool := decide (k ≤ ones x)
end Mod3

/-!
# Taps

Take a circuit `D` and let some of the places that read one of its wires see something else in place of
that wire's value: always `false`, always `true`, or its complement. That is a **tap**. This file says
what a circuit computes under taps, and gives a check, `tapFreeB`, that Lean's kernel can run on a whole
table of circuits: it says `true` only if no two taps make the circuit compute a given function.

Why taps. Let a circuit `C` for a function of six bits be a smallest circuit `D` of that function with
one input fixed, plus two more gates that read that input. Where the input has the fixed value, `C` is
`D`. Where it has the other value, each of the two gates is a constant or the complement of the wire it
stands for, so the places that read it see `false`, `true` or the complement. So `C`, with the input at
its other value, is `D` with at most two taps.

A **place** is a number: `2 * i` is the first wire that gate number `i` reads, `2 * i + 1` its second,
and `2 * L` is the output of a circuit of `L` gates.
-/

namespace Mod3

/-- A tap: the wire, a set of places as the bits of a number, and what those places see in place of the
wire's value: `sub = 0` for `false`, `1` for `true`, anything else for the complement. A place is tapped
only if it is in the set and really reads that wire. -/
structure Tap where
  wire : Nat
  places : Nat
  sub : Nat

/-- What a tapped place sees where the wire's value is `v`. -/
def Tap.see (t : Tap) (v : Bool) : Bool :=
  if t.sub = 0 then false else if t.sub = 1 then true else !v

/-- What is read at place `p` from wire `w`, whose value is `v`, under the taps `ts`: the first tap on
wire `w` whose set holds `p` decides; with none, it is `v`. -/
def readAt : List Tap → Nat → Nat → Bool → Bool
  | [], _, _, v => v
  | t :: ts, p, w, v => if t.wire = w ∧ t.places.testBit p = true then t.see v else readAt ts p w v

/-- Gate number `i` under taps: as `Gate.eval`, but each of its two wires is read through `readAt`. -/
def Gate.evalTapped (ts : List Tap) (i : Nat) (g : Gate) (w : List Bool) : Bool :=
  g.op.testBit (2 * (readAt ts (2 * i) g.a (w.getD g.a false)).toNat
    + (readAt ts (2 * i + 1) g.b (w.getD g.b false)).toNat)

/-- All wire values of the tapped circuit: the gates `gs` are numbered from `i`, and `w` holds the
wires before them. -/
def runTappedFrom (ts : List Tap) : Nat → List Gate → List Bool → List Bool
  | _, [], w => w
  | i, g :: gs, w => runTappedFrom ts (i + 1) gs (w ++ [g.evalTapped ts i w])

/-- The value of the tapped circuit on the input `x`, read at wire `out`. The output is a place too. -/
def valueTapped (ts : List Tap) (gs : List Gate) (out : Nat) (x : List Bool) : Bool :=
  readAt ts (2 * gs.length) out ((runTappedFrom ts 0 gs x).getD out false)

/-- The circuit `gs`, read at `out`, under the taps `ts`, agrees with `f` on every input of length `n`. -/
def ComputesTapped (n : Nat) (gs : List Gate) (out : Nat) (ts : List Tap) (f : List Bool → Bool) : Prop :=
  ∀ k, k < 2 ^ n → valueTapped ts gs out (bits n k) = f (bits n k)

/-- No two taps make the circuit compute `f`. (A tap with an empty set of places does nothing, so this
covers one tap and no tap as well.) -/
def TapFree (n : Nat) (gs : List Gate) (out : Nat) (f : List Bool → Bool) : Prop :=
  ∀ a b : Tap, ¬ ComputesTapped n gs out [a, b] f

-- With no tap the circuit is itself.
-- The majority of three bits, with the place where its last gate reads wire 4 seeing the complement.
-- A set of places that does not read the tap's wire changes nothing.
/-! ## The check

All pairs of taps are tried at once. With `t` taps to choose from there are `t * t` pairs, and a number
of `S = t * t` bits holds one bit for each pair: bit `i * t + j` is for the pair of tap number `i`, then
tap number `j`. A wire's value on one input, for every pair at once, is such a number, and a gate works
on all pairs with a few operations on whole numbers. The inputs are gone through one at a time, and the
pairs still agreeing with `f` are kept. If none is left, no pair computes `f`.

**How the taps are numbered.** Number 0 is the tap that does nothing. Then come the taps on wire 0, on
wire 1, and so on, as `tapsOf` lists them. If `k` places read a wire, its taps are numbered from that
wire's first number `off`: the tap with set number `q` (from 1 to `2 ^ k - 1`) and substitute class `c`
(0 for `false`, 1 for `true`, 2 for the complement) has number `off + 3 * (q - 1) + c`. Set number `q`
holds the place that is number `e` among the `k` places of the wire, in order, when bit `k - 1 - e` of
`q` is set. The check never builds the list of taps; it works with these numbers.

Much of what follows is written so that a value is worked out once and then used many times
(`withNat`, and functions that hand their result to the rest of the work). That is a matter of speed
only. What the check means is the problem `tap_free_sound` of this goal.
-/

/-- `k v`, with `v` worked out once before `k` runs. The value is `k v`. -/
def withNat {α : Type} (v : Nat) (k : Nat → α) : α :=
  match v with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

/-- The places among gates numbered from `i` that read wire `s`. -/
def placesFrom : Nat → List Gate → Nat → List Nat
  | _, [], _ => []
  | i, g :: gs, s =>
    (if g.a = s then [2 * i] else []) ++ (if g.b = s then [2 * i + 1] else []) ++ placesFrom (i + 1) gs s

/-- The places that read wire `s` in the circuit `gs` read at `out`, in order. -/
def placesOf (gs : List Gate) (out s : Nat) : List Nat :=
  placesFrom 0 gs s ++ (if out = s then [2 * gs.length] else [])

/-- Every set of the given places, as the bits of a number; the empty set comes first. -/
def subsets : List Nat → List Nat
  | [] => [0]
  | p :: ps => subsets ps ++ (subsets ps).map (· ||| (1 <<< p))

/-- The taps on wire `s`: every non-empty set of the places that read it, with each of the three
substitutes. -/
def tapsOn (gs : List Gate) (out s : Nat) : List Tap :=
  ((subsets (placesOf gs out s)).filter (· != 0)).flatMap fun m => [⟨s, m, 0⟩, ⟨s, m, 1⟩, ⟨s, m, 2⟩]

/-- The taps of a circuit with `wires` wires, in the order of their numbers. -/
def tapsOf (gs : List Gate) (out wires : Nat) : List Tap :=
  ⟨0, 0, 0⟩ :: (List.range wires).flatMap (tapsOn gs out)

/-- How many places read each wire, eight bits a wire. -/
def fanoutsP (out : Nat) : List Gate → Nat
  | [] => Nat.shiftLeft 1 (Nat.mul 8 out)
  | g :: gs => Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 8 g.a)) (Nat.shiftLeft 1 (Nat.mul 8 g.b))) (fanoutsP out gs)

/-- For the wires `W - k` to `W - 1`: the first tap number of each, 32 bits a wire, and the number of
taps in all. `acc` is the next tap number and `pk` the fields so far. -/
def offsetsK {α : Type} (fanP W : Nat) : Nat → Nat → Nat → (Nat → Nat → α) → α
  | 0, acc, pk, kont => kont pk acc
  | k + 1, acc, pk, kont =>
    withNat (Nat.add acc (Nat.mul 3 (Nat.sub (Nat.pow 2 (Nat.land (Nat.shiftRight fanP (Nat.mul 8 (Nat.sub W (Nat.succ k)))) 255)) 1))) fun acc' =>
    withNat (Nat.lor pk (Nat.shiftLeft acc (Nat.mul 32 (Nat.sub W (Nat.succ k))))) fun pk' => offsetsK fanP W k acc' pk' kont

/-- One bit in each of `k` fields of width `t`: bit `i * t` for every `i < k`. -/
def lowBits (t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.lor (lowBits t k) (Nat.shiftLeft 1 (Nat.mul k t))

/-- `x <<< (3 * q * w)` for every `q` below `2 ^ k` whose bit `e` is set, all together. -/
def pat (x w e : Nat) : Nat → Nat
  | 0 => x
  | b + 1 => withNat (pat x w e b) fun P =>
      if b = e then Nat.shiftLeft P (Nat.mul (Nat.mul (Nat.pow 2 b) 3) w)
      else Nat.lor P (Nat.shiftLeft P (Nat.mul (Nat.mul (Nat.pow 2 b) 3) w))

/-- For one place: the pairs of taps in which the place sees `true` (`k1`), and two more numbers `kc`
and `kx` such that, where the wire's value is `v`, the place sees `k1 ||| (kc ^^^ (v &&& kx))`. The
place is number `e` among the `k` places that read its wire, whose taps are numbered from `off`.
(`blk` is `t` ones and `low` is `lowBits t t`: the pairs with first tap `i` are
`blk <<< (i * t)`, those with second tap `j` are `low <<< j`.) -/
def selK {α : Type} (t all blk low off k e : Nat) (kont : Nat → Nat → Nat → α) : α :=
  withNat (Nat.shiftLeft (Nat.shiftRight (pat blk t (Nat.sub (Nat.sub k 1) e) k) (Nat.mul 3 t)) (Nat.mul off t)) fun abase =>
  withNat (Nat.shiftLeft (Nat.shiftRight (pat low 1 (Nat.sub (Nat.sub k 1) e) k) 3) off) fun bbase =>
  withNat (Nat.xor all (Nat.lor (Nat.lor abase (Nat.shiftLeft abase t)) (Nat.shiftLeft abase (Nat.mul 2 t)))) fun an =>
  withNat (Nat.lor (Nat.shiftLeft abase t) (Nat.land an (Nat.shiftLeft bbase 1))) fun k1 =>
  withNat (Nat.lor (Nat.shiftLeft abase (Nat.mul 2 t)) (Nat.land an (Nat.shiftLeft bbase 2))) fun kc =>
  withNat (Nat.xor kc (Nat.land an (Nat.xor all (Nat.lor (Nat.lor bbase (Nat.shiftLeft bbase 1)) (Nat.shiftLeft bbase 2))))) fun kx =>
    kont k1 kc kx

/-- A gate made ready: how far back its two wires are in the list of wires, the newest first (`ia`,
`ib`), the three numbers of each of its two places, and its table as four numbers: with the values `a`
and `b` the gate gives `m0 ^^^ (b &&& x01) ^^^ (a &&& (m02 ^^^ (b &&& xx)))`. -/
structure SGate where
  ia : Nat
  ib : Nat
  ka1 : Nat
  kac : Nat
  kax : Nat
  kb1 : Nat
  kbc : Nat
  kbx : Nat
  m0 : Nat
  x01 : Nat
  m02 : Nat
  xx : Nat

/-- Bit `i` of `x`, as all pairs or none. -/
def bitAll (all x i : Nat) : Nat := Nat.mul all (Nat.land (Nat.shiftRight x i) 1)

/-- The gates `gs`, numbered from `i`, made ready. `cntP` counts, eight bits a wire, the places met so
far that read each wire; `fanP` and `offP` are the fields of `fanoutsP` and `offsetsK`. -/
def prepareK {α : Type} (n t all blk low fanP offP : Nat) : Nat → Nat → List Gate → (Nat → List SGate → α) → α
  | _, cntP, [], kont => kont cntP []
  | i, cntP, g :: gs, kont =>
    selK t all blk low (Nat.land (Nat.shiftRight offP (Nat.mul 32 g.a)) 0xFFFFFFFF) (Nat.land (Nat.shiftRight fanP (Nat.mul 8 g.a)) 255)
        (Nat.land (Nat.shiftRight cntP (Nat.mul 8 g.a)) 255) fun ka1 kac kax =>
    withNat (Nat.add cntP (Nat.shiftLeft 1 (Nat.mul 8 g.a))) fun cnt1 =>
    selK t all blk low (Nat.land (Nat.shiftRight offP (Nat.mul 32 g.b)) 0xFFFFFFFF) (Nat.land (Nat.shiftRight fanP (Nat.mul 8 g.b)) 255)
        (Nat.land (Nat.shiftRight cnt1 (Nat.mul 8 g.b)) 255) fun kb1 kbc kbx =>
    withNat (Nat.add cnt1 (Nat.shiftLeft 1 (Nat.mul 8 g.b))) fun cnt2 =>
    withNat (bitAll all g.op 0) fun m0 =>
    withNat (Nat.xor m0 (bitAll all g.op 1)) fun x01 =>
    withNat (Nat.xor m0 (bitAll all g.op 2)) fun m02 =>
    withNat (Nat.xor (Nat.xor x01 (bitAll all g.op 2)) (bitAll all g.op 3)) fun xx =>
    withNat (Nat.sub (Nat.sub (Nat.add n i) 1) g.a) fun ia => withNat (Nat.sub (Nat.sub (Nat.add n i) 1) g.b) fun ib =>
    withNat (Nat.succ i) fun i' =>
      prepareK n t all blk low fanP offP i' cnt2 gs fun cntF rest =>
        kont cntF (⟨ia, ib, ka1, kac, kax, kb1, kbc, kbx, m0, x01, m02, xx⟩ :: rest)

/-- Entry number `k` of a list of numbers, 0 if there is none. -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nth xs k

/-- All wires after the gates `gs`, for every pair at once. `w` holds the wires before them, the newest
first. -/
def runS : List SGate → List Nat → List Nat
  | [], w => w
  | g :: gs, w =>
    withNat (Nat.lor g.kb1 (Nat.xor g.kbc (Nat.land (nth w g.ib) g.kbx))) fun rb =>
    withNat (Nat.xor (Nat.xor g.m0 (Nat.land rb g.x01))
        (Nat.land (Nat.lor g.ka1 (Nat.xor g.kac (Nat.land (nth w g.ia) g.kax))) (Nat.xor g.m02 (Nat.land rb g.xx)))) fun v =>
      runS gs (v :: w)

/-- The `n` input wires on input number `r`, the newest first: every pair sees the same bit. -/
def inputsS (all r : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => bitAll all r n :: inputsS all r n

/-- The pairs that give the value `want` on input number `r`. `io` says how far back the output wire
is among all wires, and `ko1`, `koc`, `kox` are the three numbers of the output place. -/
def agreeS (all n : Nat) (gs : List SGate) (io ko1 koc kox : Nat) (r : Nat) (want : Bool) : Nat :=
  match want with
  | true => Nat.lor ko1 (Nat.xor koc (Nat.land (nth (runS gs (inputsS all r n)) io) kox))
  | false => Nat.xor all (Nat.lor ko1 (Nat.xor koc (Nat.land (nth (runS gs (inputsS all r n)) io) kox)))

/-- The pairs among `alive` that give the listed value on every listed input. It stops when none is left. -/
def surviveS (all n : Nat) (gs : List SGate) (io ko1 koc kox : Nat) : List (Nat × Bool) → Nat → Nat
  | [], alive => alive
  | (r, want) :: rest, alive =>
    match Nat.land alive (agreeS all n gs io ko1 koc kox r want) with
    | 0 => 0
    | a + 1 => surviveS all n gs io ko1 koc kox rest (Nat.succ a)

/-- Every gate reads two earlier wires; the gates' own wires start at `i`. -/
def wiredFrom : Nat → List Gate → Bool
  | _, [] => true
  | i, g :: gs => decide (g.a < i) && decide (g.b < i) && wiredFrom (i + 1) gs

/-- **The check.** `rows` lists inputs with a value for each: the pair `(r, b)` says that on the input
given by the `n` low bits of `r` the value should be `b`. The check is `true` only if every gate reads
earlier wires, `out` is a wire, there are at most 100 gates, and no pair of taps makes the circuit give
the listed value on every listed input. Which inputs are listed, and in what order, is a matter of
speed: the inputs that rule out the most pairs should come first. -/
def tapFreeB (n : Nat) (gs : List Gate) (out : Nat) (rows : List (Nat × Bool)) : Bool :=
  wiredFrom n gs && decide (out < n + gs.length) && decide (gs.length ≤ 100) &&
  withNat gs.length fun L => withNat (Nat.add n L) fun W =>
  withNat (fanoutsP out gs) fun fanP =>
  offsetsK fanP W W 1 0 fun offP t =>
  decide (t < 2 ^ 32) &&
  withNat (Nat.sub (Nat.shiftLeft 1 (Nat.mul t t)) 1) fun all =>
  withNat (Nat.sub (Nat.shiftLeft 1 t) 1) fun blk =>
  withNat (lowBits t t) fun low =>
  prepareK n t all blk low fanP offP 0 0 gs fun cntF sgs =>
  selK t all blk low (Nat.land (Nat.shiftRight offP (Nat.mul 32 out)) 0xFFFFFFFF) (Nat.land (Nat.shiftRight fanP (Nat.mul 8 out)) 255)
      (Nat.land (Nat.shiftRight cntF (Nat.mul 8 out)) 255) fun ko1 koc kox =>
  withNat (Nat.sub (Nat.sub W 1) out) fun io =>
    surviveS all n sgs io ko1 koc kox rows all == 0

/-- The values of `f` on the inputs numbered in `order`, as `tapFreeB` wants them. -/
def rowsOf (n : Nat) (f : List Bool → Bool) (order : List Nat) : List (Nat × Bool) :=
  order.map fun r => (r, f (bits n r))

/-- A circuit of `k` gates from one number: twelve bits a gate, the table in the low four, then the first
wire, then the second; the first gate in the lowest twelve bits. Each field is worked out once. -/
def unpackK {α : Type} : Nat → Nat → (List Gate → α) → α
  | 0, _, k => k []
  | n + 1, x, k =>
    withNat (x % 16) fun op => withNat ((x / 16) % 16) fun a => withNat ((x / 256) % 16) fun b =>
    withNat (x / 4096) fun x' => unpackK n x' fun rest => k (⟨op, a, b⟩ :: rest)

/-- The same circuit, plainly. -/
def unpack : Nat → Nat → List Gate
  | 0, _ => []
  | n + 1, x => ⟨x % 16, (x / 16) % 16, (x / 256) % 16⟩ :: unpack n (x / 4096)

end Mod3

/-!
# Mod3 that are the same up to a rearrangement

Five ways to rewrite a circuit without changing what it is: exchange two inputs, exchange the two wires
of a gate, drop the unused bits of a table, complement an inner gate, and exchange two neighbouring
gates. `Reach n D D'` says that `D'` is got from `D` by such steps. The list of smallest circuits in
this goal holds one circuit of each family under these steps, so a statement about every circuit of the
list reaches every smallest circuit only through `Reach`.
-/

namespace Mod3

/-- `i` and `j` exchanged, every other number left alone. -/
def swapNat (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

/-- The circuit with wires `i` and `j` exchanged wherever a gate reads them. With `i` and `j` inputs,
that is the circuit with the two inputs exchanged. -/
def swapWires (i j : Nat) (gs : List Gate) : List Gate :=
  gs.map fun g => ⟨g.op, swapNat i j g.a, swapNat i j g.b⟩

/-- A table with its two wires exchanged: entries 1 and 2 change places. Bits above the fourth go. -/
def transposeOp (op : Nat) : Nat := (op &&& 9) ||| ((op &&& 2) <<< 1) ||| ((op &&& 4) >>> 1)

/-- Gate number `k` with its two wires exchanged. -/
def swapSides (k : Nat) (gs : List Gate) : List Gate :=
  gs.mapIdx fun i g => if i = k then ⟨transposeOp g.op, g.b, g.a⟩ else g

/-- Gate number `k` with the bits of its table above the fourth dropped. They are never read. -/
def trimTable (k : Nat) (gs : List Gate) : List Gate :=
  gs.mapIdx fun i g => if i = k then ⟨g.op % 16, g.a, g.b⟩ else g

/-- A table for a gate whose first wire is now the complement of what it was. -/
def flipA (op : Nat) : Nat := ((op &&& 3) <<< 2) ||| ((op >>> 2) &&& 3)

/-- A table for a gate whose second wire is now the complement of what it was. -/
def flipB (op : Nat) : Nat := ((op &&& 5) <<< 1) ||| ((op >>> 1) &&& 5)

/-- Gate number `k` of a circuit on `n` inputs complemented, and every gate that reads its wire given
the table that undoes it. -/
def complementGate (n k : Nat) (gs : List Gate) : List Gate :=
  gs.mapIdx fun i g =>
    if i = k then ⟨(g.op % 16) ^^^ 15, g.a, g.b⟩
    else ⟨(if g.b = n + k then flipB else id) ((if g.a = n + k then flipA else id) g.op), g.a, g.b⟩

/-- Entries `k` and `k + 1` of a list exchanged. -/
def swapAt : Nat → List Gate → List Gate
  | 0, a :: b :: rest => b :: a :: rest
  | k + 1, a :: rest => a :: swapAt k rest
  | _, gs => gs

/-- Gates number `k` and `k + 1` of a circuit on `n` inputs exchanged: they change places, and so do
their two wires wherever a gate reads them. -/
def swapGates (n k : Nat) (gs : List Gate) : List Gate :=
  swapAt k (swapWires (n + k) (n + k + 1) gs)

/-- One step. The last two need a circuit in which every gate reads earlier wires, and they leave the
last gate where it is and as it is. -/
inductive Move (n : Nat) : List Gate → List Gate → Prop
  | inputs (gs : List Gate) (i j : Nat) : i < n → j < n → Move n gs (swapWires i j gs)
  | sides (gs : List Gate) (k : Nat) : Move n gs (swapSides k gs)
  | table (gs : List Gate) (k : Nat) : Move n gs (trimTable k gs)
  | complement (gs : List Gate) (k : Nat) : wiredFrom n gs = true → k + 1 < gs.length →
      Move n gs (complementGate n k gs)
  | gates (gs : List Gate) (k : Nat) : wiredFrom n gs = true → k + 2 < gs.length →
      (gs.getD (k + 1) ⟨0, 0, 0⟩).a ≠ n + k → (gs.getD (k + 1) ⟨0, 0, 0⟩).b ≠ n + k →
      Move n gs (swapGates n k gs)

/-- `D'` is got from `D` by some number of steps. -/
inductive Reach (n : Nat) : List Gate → List Gate → Prop
  | here (gs : List Gate) : Reach n gs gs
  | next {a b c : List Gate} : Move n a b → Reach n b c → Reach n a c

/-- Some two taps make the circuit, read at its last wire, compute `f`. -/
def HasTaps (n : Nat) (gs : List Gate) (f : List Bool → Bool) : Prop :=
  ∃ a b : Tap, ComputesTapped n gs (n + gs.length - 1) [a, b] f

-- The majority of three bits, rearranged each way, is still the majority of three bits.
-- Exchanging the first two gates: they change places, and the gates that read them follow.
end Mod3
open Mod3
namespace KardashevModFourRows
def testRows : List (Nat × Bool) := rowsOf 4 (sym 4) [0,1,2,4,8,15,3,5,9,6,10,12,7,11,13,14]
def safe (x : Nat) : Bool := unpackK 7 x (fun gs => tapFreeB 4 gs 10 testRows)
def part0 : List Nat := [0x93987264e538506426106, 0x93987264e538516426106, 0x93987463854e426206106, 0x93987463854e426216106, 0x93987463854e506216106, 0x93987463854e516206106, 0x94985e706616424326108, 0x94985e706616434326108, 0x94985e716606424326108, 0x94985e716606434326108, 0x94985e742606326328106, 0x94985e74260632e328106, 0x94985e742616326328106, 0x94985e74261632e328106, 0x94986e70654e326216108, 0x94986e71654e326206108, 0x94986e742506326216108, 0x94986e742506328326106, 0x94986e74250632832e106, 0x94986e742516326206108, 0x94986e742516328326106, 0x94986e74251632832e106, 0x94986e742526326106108, 0x94986e74252632610e108]
def part1 : List Nat := [0x94986e742536326106108, 0x94986e74253632610e108, 0x94986e742536328206106, 0x94986e742536328216106, 0x94986e756424326106108, 0x94986e75642e32610e108, 0x94986e756434326106108, 0x94986e75643e32610e108, 0x94987e642524506326106, 0x94987e642524516326106, 0x94987e642534506326106, 0x94987e642534516326106, 0x95984e726636504328106, 0x95984e726636514328106, 0x95984e736626504328106, 0x95984e736626514328106, 0x95984e752606326328106, 0x95984e75260632e328106, 0x95984e752616326328106, 0x95984e75261632e328106, 0x95984e766504326328106, 0x95984e76650e32e328106, 0x95984e766514326328106, 0x95984e76651e32e328106]
def part2 : List Nat := [0x95986e72654e306218106, 0x95986e72654e316208106, 0x95986e746524326108106, 0x95986e74652e32610810e, 0x95986e746534326108106, 0x95986e74653e32610810e, 0x95986e752426306218106, 0x95986e752426316208106, 0x95986e752426326108106, 0x95986e75242632610810e, 0x95986e752426404326106, 0x95986e752426414326106, 0x95986e752436308216106, 0x95986e752436318206106, 0x95986e752436326108106, 0x95986e75243632610810e, 0x95986e752436404326106, 0x95986e752436414326106, 0x961806716542536426108, 0x961816706542536426108, 0x96983474662854e206106, 0x96983474662854e216106, 0x96983475660854e216106, 0x96983475661854e206106]
def part3 : List Nat := [0x96984e73665e328206106, 0x96984e73665e328216106, 0x96984e756604328326106, 0x96984e756604524326106, 0x96984e756604534326106, 0x96984e75660e32832e106, 0x96984e756614328326106, 0x96984e756614524326106, 0x96984e756614534326106, 0x96984e75661e32832e106, 0x96984e762506326216108, 0x96984e762506328326106, 0x96984e76250632832e106, 0x96984e762516326206108, 0x96984e762516328326106, 0x96984e76251632832e106, 0x96984e762526326106108, 0x96984e76252632610e108, 0x96984e762536326106108, 0x96984e76253632610e108, 0x96984e762536328206106, 0x96984e762536328216106, 0x96985e73664e308216106, 0x96985e73664e318206106]
def part4 : List Nat := [0x96985e746624404326106, 0x96985e746624414326106, 0x96985e746634404326106, 0x96985e746634414326106, 0x96985e762426306218106, 0x96985e762426316208106, 0x96985e762426326108106, 0x96985e76242632610810e, 0x96985e762426404326106, 0x96985e762426414326106, 0x96985e762436308216106, 0x96985e762436318206106, 0x96985e762436326108106, 0x96985e76243632610810e, 0x96985e762436404326106, 0x96985e762436414326106, 0x971806616536424426108, 0x971806616536434426108, 0x971806616536528426108, 0x971806616546328326108, 0x97180661654632832e10e, 0x971806616546424326108, 0x971806616546434326108, 0x971806616546524326108]
def part5 : List Nat := [0x971806616546534326108, 0x97180664e536516426108, 0x97180665e646326216108, 0x971816606536424426108, 0x971816606536434426108, 0x971816606536528426108, 0x971816606546328326108, 0x97181660654632832e10e, 0x971816606546424326108, 0x971816606546434326108, 0x971816606546524326108, 0x971816606546534326108, 0x97181664e536506426108, 0x97181665e646326206108, 0x971826636546404328106, 0x971826636546414328106, 0x971826636546504328106, 0x971826636546514328106, 0x971836626546404328106, 0x971836626546414328106, 0x971836626546504328106, 0x971836626546514328106, 0x97183664e538506426106, 0x97183664e538516426106]
def part6 : List Nat := [0x97183665e646328206106, 0x97183665e646328216106, 0x971842606536516426108, 0x971842606546326328106, 0x97184260654632e328106, 0x971842616536506426108, 0x971842616546326328106, 0x97184261654632e328106, 0x971842656636426106108, 0x97184265663642610e108, 0x971846652636526108106, 0x971846652636526404106, 0x971846652636526414106, 0x97184665e63652610810e, 0x971852606546326328106, 0x97185260654632e328106, 0x971852616546326328106, 0x97185261654632e328106, 0x971852646636526108106, 0x97185264663652610810e, 0x971852646636526404106, 0x971852646636526414106, 0x971856642636426106108, 0x97185664e63642610e108]
def part7 : List Nat := [0x97983475864e506426106, 0x97983475864e516426106, 0x97983476854e426206106, 0x97983476854e426216106, 0x97983476854e506216106, 0x97983476854e516206106, 0x97984265e604326216108, 0x97984265e614326206108, 0x97984e764524506326106, 0x97984e764524516326106, 0x97984e764534506326106, 0x97984e764534516326106, 0x97985264e624306218106, 0x97985264e624316208106, 0x97986254e434328206106, 0x97986254e434328216106, 0x97986254e534308216106, 0x97986254e534318206106, 0x981706626516436328108, 0x981706626516436424108, 0x98170662654e436216108, 0x981706636516426328108, 0x981706636516426424108, 0x98170663654e426216108]
def part8 : List Nat := [0x981706646516326328108, 0x98170664651632e32810e, 0x98170664654e326216108, 0x981706652536426218106, 0x981716626506436328108, 0x981716626506436424108, 0x98171662654e436206108, 0x981716636506426328108, 0x981716636506426424108, 0x98171663654e426206108, 0x981716646506326328108, 0x98171664650632e32810e, 0x98171664654e326206108, 0x981716652536426208106, 0x98172660654e536218106, 0x98172661654e536208106, 0x98172663654e506218106, 0x98172663654e516208106, 0x981726646536328108106, 0x98172664653632e10810e, 0x981726646536524108106, 0x981726646536524404106, 0x981726646536524414106, 0x98172664653652e10810e]
def part9 : List Nat := [0x981726652536426108106, 0x98172665253642610810e, 0x981726652536426404106, 0x981726652536426414106, 0x981726656436328106108, 0x98172665643632e10e108, 0x981726656436424106108, 0x98172665643642e10e108, 0x98172665654e306218106, 0x98172665654e316208106, 0x98172665664e306218106, 0x98172665664e316208106, 0x98173663854e426206106, 0x98173663854e426216106, 0x98173663854e506216106, 0x98173663854e516206106, 0x981736646526328108106, 0x98173664652632e10810e, 0x981736646526524108106, 0x981736646526524404106, 0x981736646526524414106, 0x98173664652652e10810e, 0x98173664654e328206106, 0x98173664654e328216106]
def part10 : List Nat := [0x981736652506426218106, 0x981736652516426208106, 0x981736652526426108106, 0x98173665252642610810e, 0x981736652526426404106, 0x981736652526426414106, 0x981736656426328106108, 0x98173665642632e10e108, 0x981736656426424106108, 0x98173665642642e10e108, 0x98173665654e308216106, 0x98173665654e318206106, 0x98173665664e308216106, 0x98173665664e318206106, 0x981742626506436216108, 0x981742626516436206108, 0x981742636506426216108, 0x981742636516426206108, 0x981742636526426106108, 0x98174263652642610e108, 0x981742636536426106108, 0x98174263653642610e108, 0x981742646506326216108, 0x981742646506328326106]
def part11 : List Nat := [0x98174264650632832e106, 0x981742646516326206108, 0x981742646516328326106, 0x98174264651632832e106, 0x981742646526326106108, 0x98174264652632610e108, 0x981742646536326106108, 0x98174264653632610e108, 0x981742646536328206106, 0x981742646536328216106, 0x981746636524526108106, 0x981746636524526404106, 0x981746636524526414106, 0x98174663652e52610810e, 0x981746636534526108106, 0x981746636534526404106, 0x981746636534526414106, 0x98174663653e52610810e, 0x981746636628526108106, 0x981746636628526404106, 0x981746636628526414106, 0x98174663662854e206106, 0x98174663662854e216106, 0x98174663662e52610810e]
def part12 : List Nat := [0x981746642524506326106, 0x981746642524516326106, 0x981746642534506326106, 0x981746642534516326106, 0x981746656326328106108, 0x98174665632632e10e108, 0x981746656328326108106, 0x98174665632832e10e106, 0x98174665632e32610810e, 0x98174665632e32810610e, 0x981746656524326108106, 0x981746656524404326106, 0x981746656524414326106, 0x98174665652e32610810e, 0x981746656534326108106, 0x981746656534404326106, 0x981746656534414326106, 0x98174665653e32610810e, 0x981746656624326108106, 0x981746656624404326106, 0x981746656624414326106, 0x98174665662e32610810e, 0x981746656634326108106, 0x981746656634404326106]
def part13 : List Nat := [0x981746656634414326106, 0x98174665663e32610810e, 0x981752656426306218106, 0x981752656426316208106, 0x981752656426326108106, 0x98175265642632610810e, 0x981752656426404326106, 0x981752656426414326106, 0x981752656436308216106, 0x981752656436318206106, 0x981752656436326108106, 0x98175265643632610810e, 0x981752656436404326106, 0x981752656436414326106, 0x981756636424426106108, 0x98175663642e42610e108, 0x981756636434426106108, 0x98175663643e42610e108, 0x98175663660854e216106, 0x98175663661854e206106, 0x981756636628426106108, 0x98175663662e42610e108, 0x981756646326328108106, 0x98175664632632e10810e]
def part14 : List Nat := [0x981756646328326106108, 0x98175664632832e10610e, 0x98175664632e32610e108, 0x98175664632e32810e106, 0x981756646404328326106, 0x98175664640e32832e106, 0x981756646414328326106, 0x98175664641e32832e106, 0x981756646424326106108, 0x98175664642e32610e108, 0x981756646434326106108, 0x98175664643e32610e108, 0x981756646604328326106, 0x981756646604524326106, 0x981756646604534326106, 0x98175664660e32832e106, 0x981756646614328326106, 0x981756646614524326106, 0x981756646614534326106, 0x98175664661e32832e106, 0x981756646624326106108, 0x98175664662e32610e108, 0x981756646634326106108, 0x98175664663e32610e108]
def part15 : List Nat := [0x98175873664e506426106, 0x98175873664e516426106, 0x981762646506326216108, 0x981762646506328326106, 0x98176264650632832e106, 0x981762646516326206108, 0x981762646516328326106, 0x98176264651632832e106, 0x981762646526326106108, 0x98176264652632610e108, 0x981762646536326106108, 0x98176264653632610e108, 0x981762646536328206106, 0x981762646536328216106, 0x981762656426306218106, 0x981762656426316208106, 0x981762656426326108106, 0x98176265642632610810e, 0x981762656426404326106, 0x981762656426414326106, 0x981762656436308216106, 0x981762656436318206106, 0x981762656436326108106, 0x98176265643632610810e]
def part16 : List Nat := [0x981762656436404326106, 0x981762656436414326106, 0x981764746524506326106, 0x981764746524516326106, 0x981764746534506326106, 0x981764746534516326106, 0x981766546404326328106, 0x98176654640e32e328106, 0x981766546414326328106, 0x98176654641e32e328106, 0x981766546504326328106, 0x98176654650e32e328106, 0x981766546514326328106, 0x98176654651e32e328106, 0x98176873654e426206106, 0x98176873654e426216106, 0x98176873654e506216106, 0x98176873654e516206106, 0x98974265432e32610e108, 0x98974265432e32810e106, 0x98974265462e32610e108, 0x98974265463e32610e108, 0x98974465232632e10810e, 0x98974465232832e10610e]
def part17 : List Nat := [0x98974e65e326328108106, 0x98974e65e328326106108, 0x98974e65e624326106108, 0x98974e65e634326106108, 0x98975264240e32e328106, 0x98975264241e32e328106, 0x98975264432e32610810e, 0x98975264432e32810610e, 0x98975264462e32610810e, 0x98975264463e32610810e, 0x98975464232632e10e108, 0x98975464232832e10e106, 0x98975e64e326328106108, 0x98975e64e328326108106, 0x98975e64e404326328106, 0x98975e64e414326328106, 0x98975e64e624326108106, 0x98975e64e634326108106, 0x98976254240e32832e106, 0x98976254241e32832e106, 0x98976e54e404328326106, 0x98976e54e414328326106, 0x98976e54e524404326106, 0x98976e54e524414326106]
def part18 : List Nat := [0x98976e54e534404326106, 0x98976e54e534414326106]
def allRows : List Nat := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18].flatten
end KardashevModFourRows

open Mod3
abbrev Mod3.five_zero_splice.Statement : Prop :=
  Mod3.low_4_0.Statement → HasSize 5 (mod3 0) 9 →
    ∃ D : List Gate, D.length=7 ∧ Computes 4 D 10 (sym 9) ∧ HasTaps 4 D (sym 4)
abbrev Mod3.four_zero_cover.Statement : Prop :=
  Mod3.low_4_0.Statement → ∀ D : List Gate, D.length=7 → Computes 4 D 10 (sym 9) →
    ∃ x∈KardashevModFourRows.allRows, Reach 4 D (unpack 7 x)
abbrev Mod3.four_zero_no_taps.Statement : Prop :=
  ∀ (D : List Gate) (x : Nat), x∈KardashevModFourRows.allRows →
    Reach 4 D (unpack 7 x) → ¬HasTaps 4 D (sym 4)
end
