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
