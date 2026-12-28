module
public import Parisi.SingleTransfer.Statements.Symmetry

namespace Parisi.SingleTransfer.Proofs

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem stg_sign_pm (b : Bool) :
    Parisi.sign b = 1 ∨ Parisi.sign b = -1 := by
  cases b <;> simp [Parisi.sign]

private theorem stg_sign_decide_mul (t s : Bool) :
    Parisi.sign (decide (t = s)) * Parisi.sign t = Parisi.sign s := by
  cases t <;> cases s <;> simp [Parisi.sign]

private theorem stg_spinProduct_involutive (τ : Parisi.Spin (Parisi.Torus d L)) :
    Function.Involutive (Parisi.Local.spinProduct τ) := by
  intro σ
  funext i
  show decide (τ i = decide (τ i = σ i)) = σ i
  generalize τ i = t
  generalize σ i = s
  cases t <;> cases s <;> simp

private theorem stg_edgeSign_spinProduct_mul (τ σ : Parisi.Spin (Parisi.Torus d L))
    (e : Parisi.Edge (Parisi.Torus d L)) :
    Parisi.edgeSign (Parisi.Local.spinProduct τ σ) e * Parisi.edgeSign τ e =
      Parisi.edgeSign σ e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | h i j =>
    have h1 : Parisi.sign (Parisi.Local.spinProduct τ σ i) * Parisi.sign (τ i) =
        Parisi.sign (σ i) :=
      stg_sign_decide_mul (τ i) (σ i)
    have h2 : Parisi.sign (Parisi.Local.spinProduct τ σ j) * Parisi.sign (τ j) =
        Parisi.sign (σ j) :=
      stg_sign_decide_mul (τ j) (σ j)
    show (Parisi.sign (Parisi.Local.spinProduct τ σ i) *
        Parisi.sign (Parisi.Local.spinProduct τ σ j)) *
        (Parisi.sign (τ i) * Parisi.sign (τ j)) =
      Parisi.sign (σ i) * Parisi.sign (σ j)
    linear_combination
      (Parisi.sign (Parisi.Local.spinProduct τ σ j) * Parisi.sign (τ j)) * h1 +
        Parisi.sign (σ i) * h2

private theorem stg_edgeSign_pm (τ : Parisi.Spin (Parisi.Torus d L))
    (e : Parisi.Edge (Parisi.Torus d L)) :
    Parisi.edgeSign τ e = 1 ∨ Parisi.edgeSign τ e = -1 := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | h i j =>
    show Parisi.sign (τ i) * Parisi.sign (τ j) = 1 ∨
      Parisi.sign (τ i) * Parisi.sign (τ j) = -1
    rcases stg_sign_pm (τ i) with h1 | h1 <;> rcases stg_sign_pm (τ j) with h2 | h2 <;>
      norm_num [h1, h2]

private theorem stg_feature_spinProduct_mul (τ σ : Parisi.Spin (Parisi.Torus d L))
    (f : Parisi.Features (Parisi.Torus d L)) :
    Parisi.feature (Parisi.Local.spinProduct τ σ) f * Parisi.feature τ f =
      Parisi.feature σ f := by
  rcases f with v | e
  · exact stg_sign_decide_mul (τ v) (σ v)
  · exact stg_edgeSign_spinProduct_mul τ σ e

private theorem stg_feature_pm (τ : Parisi.Spin (Parisi.Torus d L))
    (f : Parisi.Features (Parisi.Torus d L)) :
    Parisi.feature τ f = 1 ∨ Parisi.feature τ f = -1 := by
  rcases f with v | e
  · exact stg_sign_pm (τ v)
  · exact stg_edgeSign_pm τ e

private theorem stg_amplitudeEnergy_gauge (a : Parisi.Noise (Parisi.Torus d L))
    (τ σ : Parisi.Spin (Parisi.Torus d L)) (w : Parisi.Noise (Parisi.Torus d L)) :
    Parisi.amplitudeEnergy a (Parisi.Local.gaugeNoise τ w)
        (Parisi.Local.spinProduct τ σ) =
      Parisi.amplitudeEnergy a w σ := by
  unfold Parisi.amplitudeEnergy
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := stg_feature_spinProduct_mul τ σ f
  show a f * (Parisi.feature τ f * w f) * Parisi.feature (Parisi.Local.spinProduct τ σ) f =
    a f * w f * Parisi.feature σ f
  linear_combination (a f * w f) * h

private theorem stg_profileEnergy_gauge (p : Parisi.Parameters)
    (τ σ : Parisi.Spin (Parisi.Torus d L)) (w : Parisi.Noise (Parisi.Torus d L)) :
    Parisi.profileEnergy p (Parisi.torusK d L) (Parisi.Local.gaugeNoise τ w)
        (Parisi.Local.spinProduct τ σ) =
      Parisi.profileEnergy p (Parisi.torusK d L) w σ :=
  stg_amplitudeEnergy_gauge (Parisi.amplitudes p (Parisi.torusK d L)) τ σ w

private theorem stg_gauge_signed (τ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.ST.Signed (Parisi.Local.gaugeNoise τ) :=
  ⟨Equiv.refl _, Parisi.feature τ, stg_feature_pm τ, fun _ _ => rfl⟩

private theorem stg_signedVec_signed (τ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.ST.Signed (Parisi.Spatial.signedVec τ) :=
  ⟨Equiv.refl _, fun x => Parisi.sign (τ x), fun x => stg_sign_pm (τ x), fun _ _ => rfl⟩

private theorem stg_twist_signedVec_spin (τ σ : Parisi.Spin (Parisi.Torus d L))
    (x : Parisi.Torus d L → ℝ) :
    Parisi.Spatial.twist (fun _ => 1) (Parisi.Spatial.signedVec τ x)
        (Parisi.Local.spinProduct τ σ) =
      Parisi.Spatial.twist (fun _ => 1) x σ := by
  unfold Parisi.Spatial.twist
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : Parisi.sign (Parisi.Local.spinProduct τ σ v) * Parisi.sign (τ v) =
      Parisi.sign (σ v) :=
    stg_sign_decide_mul (τ v) (σ v)
  show 1 * (Parisi.sign (τ v) * x v) * Parisi.sign (Parisi.Local.spinProduct τ σ v) =
    1 * x v * Parisi.sign (σ v)
  linear_combination (x v) * h

public theorem StGaugeAction : Parisi.StGaugeActionStatement := by
  unfold Parisi.StGaugeActionStatement
  intro p d L τ
  unfold Parisi.ST.Compatible
  exact ⟨stg_gauge_signed τ, stg_signedVec_signed τ,
    Function.Involutive.bijective (stg_spinProduct_involutive τ),
    fun w σ => stg_profileEnergy_gauge p τ σ w,
    fun x σ => stg_twist_signedVec_spin τ σ x⟩

end Parisi.SingleTransfer.Proofs
