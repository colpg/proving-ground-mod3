import Mod3.Statements
open Mod3 KardashevSmallRUP KardashevFourRUP KardashevFourNormal KardashevModuloNormal KardashevModuloBridge
theorem Mod3.four_m_exhaust_by_bands
    (early : Mod3.four_m_band1_0.Statement)
    (late : Mod3.four_m_band1_1.Statement) : Mod3.four_m_exhaust.Statement := by
  intro v h
  have both : Step front 7665 59280 := step_trans early late
  have bad := both v h 59279 (by decide)
  have e : front 59279=⟨0,0⟩ := rfl
  rw [e] at bad
  rcases bad with ⟨i,z,_⟩ | ⟨i,z,_⟩ <;> simp at z
