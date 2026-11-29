import Cuts.exact_3_2_split
import Proofs.up_3_2
import Proofs.low_3_2
-- The closing proof of cut exact_3_2_split: written from names, and judged like any other answer.

theorem Mod3.exact_3_2 : Mod3.exact_3_2.Statement := Mod3.exact_3_2_split Mod3.up_3_2 Mod3.low_3_2
