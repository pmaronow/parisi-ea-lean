-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SKMB.Targets.Section4Variance
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace SKMB.SpinGlass.Targets

theorem stepD2_pos {A A' A'' : ℝ → ℝ} {m v : ℝ}
    (hm : 0 ≤ m) (hA : HasLinearGrowth A) (hC2 : HasParisiC2 A A' A'')
    (hAm : Measurable A) (hA'm : Measurable A') (hA''m : Measurable A'')
    (hpos : ∀ y, 0 < A'' y) (x : ℝ) :
    0 < stepD2 A A' A'' m v x := by
  have hE : 0 < tiltE A m v x := tiltE_pos hA hAm x
  have hQ : 0 < tiltQ A A'' m v x := by
    apply (integral_pos_iff_support_of_nonneg
      (fun z => (mul_pos (hpos _) (Real.exp_pos _)).le)
      (integrable_tiltQ hC2.abs_second_le_one hA hAm hA''m x)).mpr
    have hs : Function.support (fun z => A'' (x + Real.sqrt v * z) *
        Real.exp (m * A (x + Real.sqrt v * z))) = Set.univ := by
      ext z
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (mul_pos (hpos _) (Real.exp_pos _)).ne'
    rw [hs]
    simp
  have hCS : tiltP A A' m v x ^ 2 ≤ tiltR A A' m v x * tiltE A m v x :=
    sq_integral_mul_le hC2.abs_first_le_one hA hAm hA'm x
  have hvar : 0 ≤ tiltR A A' m v x / tiltE A m v x -
      (tiltP A A' m v x / tiltE A m v x) ^ 2 := by
    rw [sub_nonneg, div_pow, div_le_div_iff₀ (by positivity) hE]
    nlinarith [hCS, hE.le]
  exact add_pos_of_pos_of_nonneg (div_pos hQ hE) (mul_nonneg hm hvar)

theorem strictConvexOn_of_hasParisiC2_pos {A A' A'' : ℝ → ℝ}
    (hC2 : HasParisiC2 A A' A'') (hpos : ∀ x, 0 < A'' x) :
    StrictConvexOn ℝ Set.univ A := by
  apply strictConvexOn_of_deriv2_pos convex_univ
    (continuous_iff_continuousAt.mpr (fun x => (hC2.1 x).continuousAt)).continuousOn
  intro x _
  have hd : deriv A = A' := funext fun y => (hC2.1 y).deriv
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, hd,
    (hC2.2.1 x).deriv] using hpos x

theorem log_cosh_second_pos (x : ℝ) : 0 < 1 - (Real.sinh x / Real.cosh x) ^ 2 := by
  have hc := Real.cosh_pos x
  have hi := Real.cosh_sq_sub_sinh_sq x
  rw [sub_pos, div_pow, div_lt_one (sq_pos_of_pos hc)]
  linarith

theorem parisiFSecond_pos {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) (x : ℝ) :
    0 < parisiFSecond s β j x := by
  induction j generalizing x with
  | zero => exact log_cosh_second_pos x
  | succ j ih =>
    exact stepD2_pos (s.m_nonneg (by omega)) (parisiF_hasLinearGrowth s β j)
      (parisiF_C2_props s β j).1 (parisiF_measurable s β j)
      (parisiF_C2_props s β j).2.1 (parisiF_C2_props s β j).2.2 ih x

theorem strictConvexOn_parisiF {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) :
    StrictConvexOn ℝ Set.univ (parisiF s β j) :=
  strictConvexOn_of_hasParisiC2_pos (parisiF_C2_props s β j).1 (parisiFSecond_pos s β j)

theorem strictMono_parisiFDeriv {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) :
    StrictMono (parisiFDeriv s β j) :=
  strictMono_of_hasDerivAt_pos (parisiF_C2_props s β j).1.2.1 (parisiFSecond_pos s β j)

theorem parisiStep_even {A : ℝ → ℝ} (hA : Function.Even A) (m v : ℝ) :
    Function.Even (parisiStep m v A) := by
  have hp : MeasurePreserving (fun z : ℝ => -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by simpa using (gaussianReal_map_neg (μ := 0) (v := 1))⟩
  intro x
  have H (f : ℝ → ℝ) :
      (∫ z, f (A (-x + Real.sqrt v * z)) ∂gaussianReal 0 1) =
        ∫ z, f (A (x + Real.sqrt v * z)) ∂gaussianReal 0 1 := by
    have he (z : ℝ) : A (-x + Real.sqrt v * z) = A (x + Real.sqrt v * (-z)) := by
      rw [show -x + Real.sqrt v * z = -(x + Real.sqrt v * (-z)) by ring, hA]
    simp_rw [he]
    exact hp.integral_comp measurableEmbedding_neg (fun z : ℝ => f (A (x + Real.sqrt v * z)))
  unfold parisiStep
  split_ifs
  · exact H id
  · rw [H (fun z => Real.exp (m * z))]

theorem parisiF_even {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) :
    Function.Even (parisiF s β j) := by
  induction j with
  | zero => intro x; simp [parisiF, Real.cosh_neg]
  | succ j ih => exact parisiStep_even ih _ _

theorem eq_of_sub_translate_eq_const_of_strictMono_deriv {A A' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt A (A' x) x) (hmono : StrictMono A')
    {x y c : ℝ} (he : ∀ z, A (x + z) - A (y + z) = c) : x = y := by
  have H := ((hd (x + 0)).comp 0 ((hasDerivAt_id 0).const_add x)).sub
    ((hd (y + 0)).comp 0 ((hasDerivAt_id 0).const_add y))
  have heq : (fun z => A (x + z) - A (y + z)) = fun _ => c := funext he
  change HasDerivAt (fun z => A (x + z) - A (y + z))
    (A' (x + 0) * 1 - A' (y + 0) * 1) 0 at H
  rw [heq] at H
  have hh := H.unique (hasDerivAt_const 0 c)
  simp only [add_zero, mul_one] at hh
  exact hmono.injective (sub_eq_zero.mp hh)

end SKMB.SpinGlass.Targets
