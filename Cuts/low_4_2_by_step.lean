import Mod3.Statements
open Mod3

theorem Mod3.low_4_2_by_step (h1 : Mod3.step.Statement) (h2 : Mod3.low_3_1.Statement) :
    Mod3.low_4_2.Statement :=
  fun h => h2 (h1 3 2 3 (by decide) (by decide) h).2
