import Mod3.Statements

/-! 3 gates: whether all three inputs are equal: the first two equal, the last two equal, and both. The kernel evaluates it on all eight inputs.
Tables: 9 is "equal", 8 is "and", 6 is "exclusive or", 14 is "or", 4 is "the first and not the second", 2 is "the second and not the first". -/

theorem Mod3.up_3_0 : Mod3.up_3_0.Statement :=
  ⟨[⟨9, 0, 1⟩, ⟨9, 1, 2⟩, ⟨8, 3, 4⟩], 5, by decide, by decide⟩
