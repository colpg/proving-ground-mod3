import Cuts.low_4_1_by_dual
import Proofs.dual
import Proofs.low_4_0
-- The closing proof of cut low_4_1_by_dual: written from names, and judged like any other answer.

theorem Mod3.low_4_1 : Mod3.low_4_1.Statement := Mod3.low_4_1_by_dual Mod3.dual Mod3.low_4_0
