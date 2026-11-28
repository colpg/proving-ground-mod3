import Mod3.Statements
open Mod3

theorem Mod3.exact_5_1_split (h1 : Mod3.up_5_1.Statement) (h2 : Mod3.low_5_1.Statement) :
    Mod3.exact_5_1.Statement :=
  ⟨h1, h2⟩
