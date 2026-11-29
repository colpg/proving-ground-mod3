import Cuts.exact_3_0_split
import Proofs.up_3_0
import Proofs.low_3_0
-- The closing proof of cut exact_3_0_split: written from names, and judged like any other answer.

theorem Mod3.exact_3_0 : Mod3.exact_3_0.Statement := Mod3.exact_3_0_split Mod3.up_3_0 Mod3.low_3_0
