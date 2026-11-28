import Mod3.Statements
open Mod3

theorem Mod3.low_5_2_by_dual (h1 : Mod3.dual.Statement) (h2 : Mod3.low_5_0.Statement) :
    Mod3.low_5_2.Statement :=
  fun h => h2 (h1 5 2 9 (by decide) (by decide) h)
