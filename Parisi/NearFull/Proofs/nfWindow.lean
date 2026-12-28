module
public import Parisi.NearFull.Statements.Selection

namespace Parisi.NearFull.Proofs

open MeasureTheory Set

theorem nfWindow_length_aux (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    volume.real (Ioo (1 - ε / 2) (1 : ℝ)) = ε / 2 := by
  rw [Real.volume_real_Ioo_of_le (by linarith [hε.1])]
  ring

public theorem nfWindow : Parisi.nfWindowStatement := by
  intro f ε hε hint hnn hlt
  by_contra hcon
  have key : ∀ α ∈ Ioo (1 - ε / 2) (1 : ℝ), ε / 4 ≤ f α := by
    intro α hα
    by_contra h
    exact hcon ⟨α, ⟨by linarith [hα.1, hε.2], hα.2⟩, hα.1, not_le.mp h⟩
  have hJ : Ioo (1 - ε / 2) (1 : ℝ) ⊆ Ioo (0 : ℝ) 1 :=
    fun α hα => ⟨by linarith [hα.1, hε.2], hα.2⟩
  have hint' : IntegrableOn f (Ioo (1 - ε / 2) (1 : ℝ)) := hint.mono_set hJ
  have hlow : ε / 4 * volume.real (Ioo (1 - ε / 2) (1 : ℝ)) ≤
      ∫ α in Ioo (1 - ε / 2) (1 : ℝ), f α :=
    setIntegral_ge_of_const_le_real measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) key hint'
  rw [nfWindow_length_aux ε hε] at hlow
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hnn x hx
  have hsub : Ioo (1 - ε / 2) (1 : ℝ) ≤ᵐ[volume] Ioo (0 : ℝ) 1 :=
    ae_of_all _ fun x hx => hJ hx
  have hmono : ∫ α in Ioo (1 - ε / 2) (1 : ℝ), f α ≤ ∫ α in Ioo (0 : ℝ) 1, f α :=
    setIntegral_mono_set hint hnn' hsub
  have hsq : ε / 4 * (ε / 2) = ε ^ 2 / 8 := by ring
  rw [hsq] at hlow
  linarith

end Parisi.NearFull.Proofs
