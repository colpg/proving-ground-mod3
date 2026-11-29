import Mod3.Statements

/-! 4 gates: exactly one input is true: the parity of the three, and not both of the first two. The kernel evaluates it on all eight inputs.
Tables: 9 is "equal", 8 is "and", 6 is "exclusive or", 14 is "or", 4 is "the first and not the second", 2 is "the second and not the first". -/

theorem Mod3.up_3_1 : Mod3.up_3_1.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 3, 2⟩, ⟨8, 0, 1⟩, ⟨4, 4, 5⟩], 6, by decide, by decide⟩
