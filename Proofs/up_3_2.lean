import Mod3.Statements

/-! 4 gates: exactly two inputs are true: the parity is even, and one of the first two is true. The kernel evaluates it on all eight inputs.
Tables: 9 is "equal", 8 is "and", 6 is "exclusive or", 14 is "or", 4 is "the first and not the second", 2 is "the second and not the first". -/

theorem Mod3.up_3_2 : Mod3.up_3_2.Statement :=
  ⟨[⟨6, 0, 1⟩, ⟨6, 3, 2⟩, ⟨14, 0, 1⟩, ⟨2, 4, 5⟩], 6, by decide, by decide⟩
