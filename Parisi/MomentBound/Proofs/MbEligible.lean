module
public import Parisi.MomentBound.Statements.Transfer

namespace Parisi.MomentBound.Proofs

open Parisi Parisi.Spatial

private theorem mbCoeff_zero_of_mem_mbB (d : Dim) (L : Side) (z : Torus d L) (hz : z ∈ mbB d L) :
    mbCoeff (0 : Torus d L) z = 0 := by
  have hc : z = 0 ∨ z = 0 + unit d L := by
    rcases Finset.mem_insert.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [zero_add]; exact Finset.mem_singleton.mp h)
  unfold mbCoeff
  split_ifs
  rfl

private theorem mbX_zero_eq_of_agree (d : Dim) (L : Side) (hrep : mbRep d L)
    (σ τ : Config d L)
    (h : ∀ i < 2, ∀ x ∈ (mbB d L)ᶜ, σ i x = τ i x) :
    mbX d L σ 0 = mbX d L τ 0 := by
  rw [hrep σ 0, hrep τ 0]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ mbB d L
  · rw [mbCoeff_zero_of_mem_mbB d L z hz, zero_mul, zero_mul]
  · have hzc : z ∈ (mbB d L)ᶜ := Finset.mem_compl.mpr hz
    have h0 : σ 0 z = τ 0 z := h 0 (by norm_num) z hzc
    have h1 : σ 1 z = τ 1 z := h 1 (by norm_num) z hzc
    unfold u
    rw [h0, h1]

public theorem MbEligible : Parisi.MbEligibleStatement := by
  unfold Parisi.MbEligibleStatement
  intro d L m hrep hff
  unfold Parisi.Spatial.eligible
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ hστ
    have h : mbX d L σ 0 = mbX d L τ 0 := hff 0 σ τ hστ
    simp only [mbU, h]
  · intro σ
    simp only [mbU]
    exact pow_nonneg (abs_nonneg _) _
  · intro σ τ h
    have h' : mbX d L σ 0 = mbX d L τ 0 := mbX_zero_eq_of_agree d L hrep σ τ h
    simp only [mbU, h']

end Parisi.MomentBound.Proofs
