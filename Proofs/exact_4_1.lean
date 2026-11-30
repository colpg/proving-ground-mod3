import Cuts.exact_4_1_split
import Proofs.up_4_1
import Proofs.low_4_1
-- The closing proof of cut exact_4_1_split: written from names, and judged like any other answer.

theorem Mod3.exact_4_1 : Mod3.exact_4_1.Statement := Mod3.exact_4_1_split Mod3.up_4_1 Mod3.low_4_1
