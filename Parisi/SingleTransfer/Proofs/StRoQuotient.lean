module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST

theorem roMean_div_aux {d : Dim} {L : Side} (E : X d L → ℝ) (Z : ℝ) (f : X d L → ℝ) :
    roMean (fun σ => E σ / Z) f = (∑ σ, E σ * f σ) / Z := by
  unfold roMean
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem hasDerivAt_sumExp_aux {d : Dim} {L : Side} (H : ℝ → X d L → ℝ) (v g : X d L → ℝ)
    (u : ℝ) (hH : ∀ σ, HasDerivAt (fun r => H r σ) (v σ) u) :
    HasDerivAt (fun r => ∑ σ, Real.exp (H r σ) * g σ)
      (∑ σ, Real.exp (H u σ) * v σ * g σ) u := by
  apply HasDerivAt.fun_sum
  intro σ _
  exact ((hH σ).exp).mul_const (g σ)

public theorem StRoQuotient : Parisi.StRoQuotientStatement := by
  intro d L H g v u hH
  dsimp only
  have hne : Nonempty (X d L) := ⟨fun _ => true⟩
  have hpos : 0 < partition (H u) :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZne : partition (H u) ≠ 0 := hpos.ne'

  have hN := hasDerivAt_sumExp_aux H v g u hH
  have hZ : HasDerivAt (fun r => partition (H r)) (∑ σ, Real.exp (H u σ) * v σ) u := by
    have h1 := hasDerivAt_sumExp_aux H v (fun _ => 1) u hH
    simp only [mul_one] at h1
    exact h1
  have hfun : (fun r => roMean (fun σ => Real.exp (H r σ) / partition (H r)) g) =
      fun r => (∑ σ, Real.exp (H r σ) * g σ) / partition (H r) := by
    funext r
    exact roMean_div_aux (fun σ => Real.exp (H r σ)) (partition (H r)) g
  rw [hfun]
  have hq := hN.div hZ hZne
  convert hq using 1

  have hA : ∑ σ, Real.exp (H u σ) * (g σ * v σ) = ∑ σ, Real.exp (H u σ) * v σ * g σ :=
    Finset.sum_congr rfl fun σ _ => by ring
  unfold roCov
  rw [roMean_div_aux (fun σ => Real.exp (H u σ)) (partition (H u)) (fun σ => g σ * v σ),
    roMean_div_aux (fun σ => Real.exp (H u σ)) (partition (H u)) g,
    roMean_div_aux (fun σ => Real.exp (H u σ)) (partition (H u)) v]
  rw [hA]
  field_simp

end Parisi.SingleTransfer.Proofs
