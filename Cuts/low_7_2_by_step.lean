import Mod3.Statements
open Mod3

theorem Mod3.low_7_2_by_step (h1 : Mod3.step.Statement) (h2 : Mod3.low_6_1.Statement) :
    Mod3.low_7_2.Statement :=
  fun h => h2 (h1 6 2 12 (by decide) (by decide) h).2
