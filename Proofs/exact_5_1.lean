import Cuts.exact_5_1_split
import Proofs.up_5_1
import Proofs.low_5_1
-- The closing proof of cut exact_5_1_split: written from names, and judged like any other answer.

theorem Mod3.exact_5_1 : Mod3.exact_5_1.Statement := Mod3.exact_5_1_split Mod3.up_5_1 Mod3.low_5_1
