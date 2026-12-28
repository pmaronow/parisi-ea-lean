module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private lemma half_odd {d : Dim} {L : Side} (r : Torus d L) (g : Field d L)
    (h : IsOdd r g) : IsOdd r (fun σ x => (1/2 : ℝ) * g σ x) := by
  unfold IsOdd at h ⊢
  intro σ x
  show (1/2 : ℝ) * g (flipped σ (x + x + r)) x = -((1/2 : ℝ) * g σ x)
  rw [h σ x]
  ring

private lemma act_shift_half {d : Dim} {L : Side} (C : Mat d L) (b : Torus d L)
    (φ : Vec d L) (hC : ∀ x y, C (x + b) (y + b) = C x y) (y : Torus d L) :
    Parisi.Spatial.act C φ (y + b) =
      2 * Parisi.Spatial.act C (fun z => (1/2 : ℝ) * φ (z + b)) y := by
  show ∑ w, C (y + b) w * φ w = 2 * ∑ z, C y z * ((1/2 : ℝ) * φ (z + b))
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight b)
  intro z
  simp only [Equiv.coe_addRight]
  rw [hC]
  ring

public theorem TayGInput : Parisi.TayGInputStatement := by
  unfold Parisi.TayGInputStatement
  intro d L hF hG hConv hChain b s a n R hs hb hs3 ha1 ha2
  unfold Parisi.tayForms at hF
  unfold Parisi.tayGFactors at hG
  unfold Parisi.tayGConv at hConv
  unfold Parisi.Spatial.chainFacts at hChain
  obtain ⟨hPhi, hOdd⟩ := (hG b s a n R hs hb hs3 ha1 ha2).1
  have hScaled := hF.2.2.2.2.2.1 n 1 (4 * R + 1) 2 (1/2 : ℝ) (Parisi.tayGPhi b s a) hPhi
  obtain ⟨F, hFV, hFW, hFM, hFval⟩ := hScaled
  have hcoef : |(1/2 : ℝ)| * 2 = 1 := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    norm_num
  have hmass : F.mass ≤ 1 := by linarith
  refine ⟨F, ?_⟩
  unfold Parisi.tayGInput Parisi.Spatial.Form.Small
  refine ⟨⟨hFV, hmass⟩, hFW, ?_, ?_⟩
  · rw [hFval]
    exact half_odd _ _ hOdd
  · intro σ y
    have hvσ : F.value σ = fun z => (1/2 : ℝ) * Parisi.Spatial.phiDiff s a.1 a.2 σ (z + b) :=
      congrFun hFval σ
    show Parisi.Spatial.row s a.1 a.2 σ (y + b) =
      Parisi.Spatial.highField s a.1 a.2 σ (y + b) +
        2 * Parisi.Spatial.act (Parisi.Spatial.convolve s) (F.value σ) y
    rw [hChain.1 s a.1 a.2 σ, Pi.add_apply, hvσ]
    congr 1
    exact act_shift_half (Parisi.Spatial.convolve s) b (Parisi.Spatial.phiDiff s a.1 a.2 σ)
      (fun x y => hConv s x y b) y

end Parisi.TaylorExpansion.Proofs
