import Cuts.exact_3_1_split
import Proofs.up_3_1
import Proofs.low_3_1
-- The closing proof of cut exact_3_1_split: written from names, and judged like any other answer.

theorem Mod3.exact_3_1 : Mod3.exact_3_1.Statement := Mod3.exact_3_1_split Mod3.up_3_1 Mod3.low_3_1
