import Mod3.Statements
open Mod3

theorem Mod3.low_4_1_by_dual (h1 : Mod3.dual.Statement) (h2 : Mod3.low_4_0.Statement) :
    Mod3.low_4_1.Statement :=
  fun h => h2 (h1 4 1 6 (by decide) (by decide) h)
