module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial
open scoped ContDiff

variable {d : Dim} {L : Side}

private lemma abs_sign_one (s : Bool) : |Parisi.sign s| = 1 := by
  cases s <;> simp [Parisi.sign]

private lemma twist_line (x : Vec d L) (j : Torus d L) (σ : Spin (Torus d L)) (t : ℝ) :
    twist (fun _ => 1) (x + t • Pi.single j 1) σ = twist (fun _ => 1) x σ + t * Parisi.sign (σ j) := by
  unfold twist
  simp only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  simp [Pi.single_apply, mul_ite, ite_mul]

private lemma weight_hasDerivAt (H : ALTable d L) (x : Vec d L) (j : Torus d L) (σ : Spin (Torus d L)) :
    HasDerivAt (fun t : ℝ => alTerminalWeight H (x + t • Pi.single j 1) σ)
      (alTerminalWeight H x σ * Parisi.sign (σ j)) 0 := by
  have h1 : (fun t : ℝ => alTerminalWeight H (x + t • Pi.single j 1) σ) =
      fun t : ℝ => Real.exp ((H σ + twist (fun _ => 1) x σ) + Parisi.sign (σ j) * t) := by
    funext t
    unfold alTerminalWeight
    rw [twist_line]
    congr 1
    ring
  rw [h1]
  have h2 : HasDerivAt (fun t : ℝ => (H σ + twist (fun _ => 1) x σ) + Parisi.sign (σ j) * t)
      (Parisi.sign (σ j)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (Parisi.sign (σ j))).const_add
      (H σ + twist (fun _ => 1) x σ)
  have h3 := h2.exp
  simpa [alTerminalWeight, mul_comm] using h3

private lemma numer_hasDerivAt (H : ALTable d L) (x : Vec d L) (i j : Torus d L) :
    HasDerivAt (fun t : ℝ => ∑ σ, alTerminalWeight H (x + t • Pi.single j 1) σ * Parisi.sign (σ i))
      (∑ σ, alTerminalWeight H x σ * Parisi.sign (σ j) * Parisi.sign (σ i)) 0 :=
  HasDerivAt.fun_sum (u := (Finset.univ : Finset (Spin (Torus d L))))
    (A := fun σ t => alTerminalWeight H (x + t • Pi.single j 1) σ * Parisi.sign (σ i))
    (A' := fun σ => alTerminalWeight H x σ * Parisi.sign (σ j) * Parisi.sign (σ i))
    (fun σ _ => (weight_hasDerivAt H x j σ).mul_const (Parisi.sign (σ i)))

private lemma denom_hasDerivAt (H : ALTable d L) (x : Vec d L) (j : Torus d L) :
    HasDerivAt (fun t : ℝ => ∑ σ, alTerminalWeight H (x + t • Pi.single j 1) σ)
      (∑ σ, alTerminalWeight H x σ * Parisi.sign (σ j)) 0 :=
  HasDerivAt.fun_sum (u := (Finset.univ : Finset (Spin (Torus d L))))
    (A := fun σ t => alTerminalWeight H (x + t • Pi.single j 1) σ)
    (A' := fun σ => alTerminalWeight H x σ * Parisi.sign (σ j))
    (fun σ _ => weight_hasDerivAt H x j σ)

private lemma terminal_sum_pos (H : ALTable d L) (x : Vec d L) :
    0 < ∑ σ, alTerminalWeight H x σ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma abs_term_one (H : ALTable d L) (x : Vec d L) (j : Torus d L) (σ : Spin (Torus d L)) :
    |alTerminalWeight H x σ * Parisi.sign (σ j)| ≤ alTerminalWeight H x σ := by
  have hw : 0 ≤ alTerminalWeight H x σ := le_of_lt (Real.exp_pos _)
  simp [abs_mul, abs_of_nonneg hw, abs_sign_one]

private lemma abs_term_two (H : ALTable d L) (x : Vec d L) (i j : Torus d L) (σ : Spin (Torus d L)) :
    |alTerminalWeight H x σ * Parisi.sign (σ j) * Parisi.sign (σ i)| ≤ alTerminalWeight H x σ := by
  have hw : 0 ≤ alTerminalWeight H x σ := le_of_lt (Real.exp_pos _)
  simp [abs_mul, abs_of_nonneg hw, abs_sign_one]

private lemma abs_ratio_le (H : ALTable d L) (x : Vec d L) (f : Spin (Torus d L) → ℝ)
    (hf : ∀ σ, |f σ| ≤ alTerminalWeight H x σ) :
    |(∑ σ, f σ) / ∑ σ, alTerminalWeight H x σ| ≤ 1 := by
  have hD := terminal_sum_pos H x
  rw [abs_div, abs_of_pos hD, div_le_one hD]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hf σ)

private lemma mean_hasDerivAt (H : ALTable d L) (x : Vec d L) (i j : Torus d L) :
    HasDerivAt (fun t : ℝ => alTerminalMean H (x + t • Pi.single j 1) i)
      ((∑ σ, alTerminalWeight H x σ * Parisi.sign (σ j) * Parisi.sign (σ i)) / (∑ σ, alTerminalWeight H x σ) -
        alTerminalMean H x i * ((∑ σ, alTerminalWeight H x σ * Parisi.sign (σ j)) / (∑ σ, alTerminalWeight H x σ)))
      0 := by
  have hD0 : (∑ σ, alTerminalWeight H x σ) ≠ 0 := (terminal_sum_pos H x).ne'
  have hne : (fun t : ℝ => ∑ σ, alTerminalWeight H (x + t • Pi.single j 1) σ) 0 ≠ 0 := by
    simp only [zero_smul, add_zero]
    exact hD0
  have h := (numer_hasDerivAt H x i j).div (denom_hasDerivAt H x j) hne
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  unfold alTerminalMean
  field_simp

private lemma abs_sub_mul_le_two (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a - b * c| ≤ 2 := by
  have hbc : |b * c| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg b, abs_nonneg c]
  rw [abs_le] at ha hbc ⊢
  constructor <;> linarith [ha.1, ha.2, hbc.1, hbc.2]

private lemma fderiv_apply_const' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E →L[ℝ] ℝ) (x : E) (hf : DifferentiableAt ℝ f x) (w v : E) :
    fderiv ℝ (fun y => f y w) x v = fderiv ℝ f x v w := by
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

public theorem ALBaseSecond : Parisi.ALBaseSecondStatement := by
  intro d L H hF hfirst i j x
  set F := backward H 1 0 with hFdef
  have hC : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hD : Differentiable ℝ (fderiv ℝ F) := hC.differentiable (by simp)
  have hG : ∀ y, fderiv ℝ F y (Pi.single i 1) = alTerminalMean H y i := fun y => (hfirst i y).1
  have hGd : Differentiable ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) :=
    hD.clm_apply (differentiable_const _)
  have h1 : alDD F i j x = fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) x (Pi.single j 1) :=
    (fderiv_apply_const' (fderiv ℝ F) x (hD x) (Pi.single i 1) (Pi.single j 1)).symm
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
  have hGline : HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • Pi.single j 1) (Pi.single i 1))
      (fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) x (Pi.single j 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (hGd x).hasFDerivAt hline (by simp)
  have hfun : (fun t : ℝ => fderiv ℝ F (x + t • Pi.single j 1) (Pi.single i 1)) =
      fun t : ℝ => alTerminalMean H (x + t • Pi.single j 1) i :=
    funext fun t => hG _
  rw [hfun] at hGline
  have hfd := hGline.unique (mean_hasDerivAt H x i j)
  have ha : |(∑ σ, alTerminalWeight H x σ * Parisi.sign (σ j) * Parisi.sign (σ i)) /
      ∑ σ, alTerminalWeight H x σ| ≤ 1 :=
    abs_ratio_le H x _ (fun σ => abs_term_two H x i j σ)
  have hc : |(∑ σ, alTerminalWeight H x σ * Parisi.sign (σ j)) /
      ∑ σ, alTerminalWeight H x σ| ≤ 1 :=
    abs_ratio_le H x _ (fun σ => abs_term_one H x j σ)
  have hb : |alTerminalMean H x i| ≤ 1 := (hfirst i x).2
  rw [h1, hfd]
  exact abs_sub_mul_le_two _ _ _ ha hb hc

end Parisi.AuxLevel.Proofs
