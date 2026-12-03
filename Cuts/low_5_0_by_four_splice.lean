import Mod3.Statements
open Mod3
theorem Mod3.low_5_0_by_four_splice (low : Mod3.low_4_0.Statement)
    (reduce : Mod3.five_zero_splice.Statement) (cover : Mod3.four_zero_cover.Statement)
    (test : Mod3.four_zero_no_taps.Statement) : Mod3.low_5_0.Statement := by
  intro h
  obtain ⟨D,len,near,far⟩ := reduce low h
  obtain ⟨x,mem,path⟩ := cover low D len near
  exact test D x mem path far
