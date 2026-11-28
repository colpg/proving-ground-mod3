import Mod3.Statements
open Mod3

theorem Mod3.mid_7_0_by_step (h1 : Mod3.step.Statement) (h2 : Mod3.low_6_2.Statement) :
    Mod3.mid_7_0.Statement :=
  fun h => h2 (h1 6 0 12 (by decide) (by decide) h).2
