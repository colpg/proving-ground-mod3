import Mod3.Statements
open Mod3

theorem Mod3.exact_6_0_split (h1 : Mod3.up_6_0.Statement) (h2 : Mod3.low_6_0.Statement) :
    Mod3.exact_6_0.Statement :=
  ⟨h1, h2⟩
