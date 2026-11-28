import Mod3.Statements
open Mod3

theorem Mod3.low_3_2_by_dual (h1 : Mod3.dual.Statement) (h2 : Mod3.low_3_1.Statement) :
    Mod3.low_3_2.Statement :=
  fun h => h2 (h1 3 2 3 (by decide) (by decide) h)
