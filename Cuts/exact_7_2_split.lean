import Mod3.Statements
open Mod3

theorem Mod3.exact_7_2_split (h1 : Mod3.up_7_2.Statement) (h2 : Mod3.low_7_2.Statement) :
    Mod3.exact_7_2.Statement :=
  ⟨h1, h2⟩
