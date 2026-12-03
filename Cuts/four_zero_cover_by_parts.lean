import Mod3.Statements
open Mod3 KardashevSmallRUP KardashevFourRUP KardashevFourNormal KardashevModuloNormal KardashevModuloBridge
theorem Mod3.four_zero_cover_by_parts (h0 : Mod3.four_m_normal.Statement) (h1 : Mod3.four_m_basis1_0.Statement) (h2 : Mod3.four_m_exhaust.Statement) : Mod3.four_zero_cover.Statement := by
  intro lower D len computes
  obtain ⟨C,path,norm⟩ := h0 lower D len computes
  apply Classical.byContradiction
  intro missing
  apply h2 (assignment C)
  exact fun i hi => h1 C norm (fun x mem eq => missing ⟨x,mem,eq ▸ path⟩) i (Nat.zero_le _) hi
