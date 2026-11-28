import Mod3.Statements
open Mod3

theorem Mod3.low_6_0_by_step (h1 : Mod3.step.Statement) (h2 : Mod3.low_5_0.Statement) :
    Mod3.low_6_0.Statement :=
  fun h => h2 (h1 5 0 9 (by decide) (by decide) h).1
