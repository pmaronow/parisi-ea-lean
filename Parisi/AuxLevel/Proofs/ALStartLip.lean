module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma sum_exp_pos {S : Type} [Fintype S] [Nonempty S] (f : S → ℝ) :
    0 < ∑ σ, Real.exp (f σ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma log_sum_exp_abs_sub_le {S : Type} [Fintype S] [Nonempty S]
    {f g : S → ℝ} {R : ℝ} (h : ∀ σ, |f σ - g σ| ≤ R) :
    |Real.log (∑ σ, Real.exp (f σ)) - Real.log (∑ σ, Real.exp (g σ))| ≤ R := by
  have hA := sum_exp_pos f
  have hB := sum_exp_pos g

  have one_sided : ∀ (u v : S → ℝ), (∀ σ, u σ ≤ v σ + R) →
      Real.log (∑ σ, Real.exp (u σ)) ≤ Real.log (∑ σ, Real.exp (v σ)) + R := by
    intro u v huv
    have hu := sum_exp_pos u
    have hv := sum_exp_pos v
    have hle : ∑ σ, Real.exp (u σ) ≤ (∑ σ, Real.exp (v σ)) * Real.exp R := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun σ _ => ?_)
      calc Real.exp (u σ) ≤ Real.exp (v σ + R) := Real.exp_le_exp.mpr (huv σ)
        _ = Real.exp (v σ) * Real.exp R := Real.exp_add _ _
    calc Real.log (∑ σ, Real.exp (u σ))
        ≤ Real.log ((∑ σ, Real.exp (v σ)) * Real.exp R) := Real.log_le_log hu hle
      _ = Real.log (∑ σ, Real.exp (v σ)) + R := by
        rw [Real.log_mul hv.ne' (Real.exp_pos R).ne', Real.log_exp]
  have h1 : ∀ σ, f σ ≤ g σ + R := fun σ => by
    have := (abs_le.mp (h σ)).2
    linarith
  have h2 : ∀ σ, g σ ≤ f σ + R := fun σ => by
    have := (abs_le.mp (h σ)).1
    linarith
  have hA' := one_sided f g h1
  have hB' := one_sided g f h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma abs_sign_eq_one (s : Bool) : |sign s| = 1 := by
  unfold sign
  cases s <;> simp

private lemma abs_twist_sub_le {d : Dim} {L : Side} (x y : Vec d L) (σ : Spin (Torus d L)) :
    |twist (fun _ => 1) x σ - twist (fun _ => 1) y σ| ≤ alN d L * ‖x - y‖ := by
  have key : twist (fun _ => 1) x σ - twist (fun _ => 1) y σ
      = ∑ z, (x z - y z) * sign (σ z) := by
    unfold twist
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [one_mul]
    ring
  rw [key]
  calc |∑ z, (x z - y z) * sign (σ z)|
      ≤ ∑ z, |(x z - y z) * sign (σ z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : Torus d L, ‖x - y‖ := by
        refine Finset.sum_le_sum (fun z _ => ?_)
        rw [abs_mul, abs_sign_eq_one, mul_one]
        have hz := norm_le_pi_norm (x - y) z
        rw [Pi.sub_apply, Real.norm_eq_abs] at hz
        exact hz
    _ = alN d L * ‖x - y‖ := by
        simp [alN, Finset.sum_const, nsmul_eq_mul]

private lemma abs_exponent_sub_le {d : Dim} {L : Side} (H G : Spin (Torus d L) → ℝ)
    (x y : Vec d L) (σ : Spin (Torus d L)) :
    |(H σ + twist (fun _ => 1) x σ) - (G σ + twist (fun _ => 1) y σ)|
      ≤ ‖H - G‖ + alN d L * ‖x - y‖ := by
  have h1 : |H σ - G σ| ≤ ‖H - G‖ := by
    have hz := norm_le_pi_norm (H - G) σ
    rw [Pi.sub_apply, Real.norm_eq_abs] at hz
    exact hz
  have e : (H σ + twist (fun _ => 1) x σ) - (G σ + twist (fun _ => 1) y σ)
      = (H σ - G σ) + (twist (fun _ => 1) x σ - twist (fun _ => 1) y σ) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 (abs_twist_sub_le x y σ))

private lemma backward_zero_sub_le {d : Dim} {L : Side} (H G : Spin (Torus d L) → ℝ)
    (x y : Vec d L) :
    |backward H 1 0 x - backward G 1 0 y| ≤ ‖H - G‖ + alN d L * ‖x - y‖ := by
  have : Nonempty (Spin (Torus d L)) := ⟨fun _ => true⟩
  have hb : ∀ (K : Spin (Torus d L) → ℝ) (z : Vec d L),
      backward K 1 0 z = Real.log (partition (fun σ => K σ + twist (fun _ => 1) z σ)) :=
    fun K z => rfl
  rw [hb, hb]
  unfold partition
  exact log_sum_exp_abs_sub_le (fun σ => abs_exponent_sub_le H G x y σ)

public theorem ALStartLip : Parisi.ALStartLipStatement := by
  unfold Parisi.ALStartLipStatement Parisi.alLip
  intro d L H G x y
  exact backward_zero_sub_le H G x y

end Parisi.AuxLevel.Proofs
