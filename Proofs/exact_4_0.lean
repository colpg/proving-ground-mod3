import Cuts.exact_4_0_split
import Proofs.up_4_0
import Proofs.low_4_0
-- The closing proof of cut exact_4_0_split: written from names, and judged like any other answer.

theorem Mod3.exact_4_0 : Mod3.exact_4_0.Statement := Mod3.exact_4_0_split Mod3.up_4_0 Mod3.low_4_0
