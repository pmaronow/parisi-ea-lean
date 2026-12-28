-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.CHEN006

open MeasureTheory ProbabilityTheory
open Set
open scoped NNReal

noncomputable section

local instance standardNormal_probability : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

private theorem continuous_sech : Continuous Paper.sech := by
  unfold Paper.sech
  exact continuous_const.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

private theorem norm_sech_sq_le_one (x : ℝ) : ‖Paper.sech x ^ 2‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Paper.sech_sq_le_one x

private theorem norm_sech_fourth_le_one (x : ℝ) : ‖Paper.sech x ^ 4‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Paper.sech_pos x).le 4)]
  exact Paper.sech_fourth_le_one x

private theorem integrable_affine_bdd {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a s : ℝ) :
    Integrable (fun z : ℝ => f (a + s * z)) SpinGlass.standardNormal := by
  have hc : Continuous (fun z : ℝ => f (a + s * z)) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun z => hb (a + s * z)

private theorem measurable_heat {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    Measurable (fun x : ℝ => SpinGlass.scalarGaussianHeat f r x) := by
  have hj : Continuous (fun p : ℝ × ℝ => f (p.1 + Real.sqrt r * p.2)) := by fun_prop
  have hm := hj.stronglyMeasurable.integral_prod_right' (ν := SpinGlass.standardNormal)
  change Measurable (fun x : ℝ => ∫ z, f (x + Real.sqrt r * z) ∂SpinGlass.standardNormal)
  exact hm.measurable

private theorem norm_heat_le_one {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (r x : ℝ) :
    ‖SpinGlass.scalarGaussianHeat f r x‖ ≤ 1 := by
  have hi : Integrable (fun z : ℝ => f (x + Real.sqrt r * z)) SpinGlass.standardNormal :=
    integrable_affine_bdd hf hb x (Real.sqrt r)
  have h := norm_integral_le_of_norm_le
    (μ := SpinGlass.standardNormal)
    (f := fun z : ℝ => f (x + Real.sqrt r * z)) (g := fun _ : ℝ => (1 : ℝ))
    (integrable_const (1 : ℝ)) (ae_of_all _ fun z => hb (x + Real.sqrt r * z))
  simpa [SpinGlass.scalarGaussianHeat] using h

private theorem integrable_heat_affine {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (r a s : ℝ) :
    Integrable (fun z : ℝ => SpinGlass.scalarGaussianHeat f r (a + s * z))
      SpinGlass.standardNormal := by
  have harg : Measurable (fun z : ℝ => a + s * z) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hm : Measurable (fun z : ℝ => SpinGlass.scalarGaussianHeat f r (a + s * z)) :=
    (measurable_heat hf r).comp harg
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun z => norm_heat_le_one hf hb r (a + s * z)

private theorem integrable_heat_sq_affine (d a s : ℝ) :
    Integrable
      (fun z : ℝ => SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 2) d (a + s * z) ^ 2)
      SpinGlass.standardNormal := by
  have harg : Measurable (fun z : ℝ => a + s * z) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hm0 : Measurable (fun z : ℝ =>
      SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 2) d (a + s * z)) :=
    (measurable_heat (continuous_sech.pow 2) d).comp harg
  have hm := hm0.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun z => ?_
  have h := norm_heat_le_one (continuous_sech.pow 2) norm_sech_sq_le_one d (a + s * z)
  have hn0 := norm_nonneg
    (SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 2) d (a + s * z))
  rw [norm_pow]
  exact pow_le_one₀ hn0 h

private theorem heat_eq_average {f : ℝ → ℝ} (hf : Measurable f) {r : ℝ}
    (hr : 0 ≤ r) (x : ℝ) :
    SpinGlass.scalarGaussianHeat f r x =
      SpinGlass.scalarGaussianAverage (Real.toNNReal r) f x := by
  have h := SpinGlass.scalarGaussianAverage_eq_standardNormal (Real.toNNReal r) hf x
  rw [Real.coe_toNNReal r hr] at h
  unfold SpinGlass.scalarGaussianHeat
  exact h.symm

private theorem heat_comp_add {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    SpinGlass.scalarGaussianHeat (fun x => SpinGlass.scalarGaussianHeat f v x) u 0 =
      SpinGlass.scalarGaussianHeat f (u + v) 0 := by
  let uN := Real.toNNReal u
  let vN := Real.toNNReal v
  have huN : (uN : ℝ) = u := Real.coe_toNNReal u hu
  have hvN : (vN : ℝ) = v := Real.coe_toNNReal v hv
  have hsum : uN + vN = Real.toNNReal (u + v) := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal u hu, Real.coe_toNNReal v hv,
      Real.coe_toNNReal (u + v) (add_nonneg hu hv)]
  have hfmeas : Measurable f := hf.measurable
  have hInt : Integrable (fun z : ℝ => f (0 + z))
      (gaussianReal 0 (uN + vN)) := by
    have hc : Continuous (fun z : ℝ => f (0 + z)) := by fun_prop
    exact Integrable.of_bound hc.aestronglyMeasurable 1
      (ae_of_all _ fun z => hb (0 + z))
  have hadd := SpinGlass.scalarGaussianAverage_add uN vN f 0 hInt
  calc
    SpinGlass.scalarGaussianHeat (fun x => SpinGlass.scalarGaussianHeat f v x) u 0 =
        SpinGlass.scalarGaussianAverage uN (fun x => SpinGlass.scalarGaussianAverage vN f x) 0 := by
          rw [heat_eq_average ((measurable_heat hf v)) hu]
          congr 1
          funext x
          exact heat_eq_average hfmeas hv x
    _ = SpinGlass.scalarGaussianAverage (uN + vN) f 0 := hadd
    _ = SpinGlass.scalarGaussianHeat f (u + v) 0 := by
          rw [hsum]
          exact (heat_eq_average hfmeas (add_nonneg hu hv) 0).symm

private theorem inner_jensen (d : ℝ) (x : ℝ) :
    (SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 2) d x) ^ 2 ≤
      SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 4) d x := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := Even.convexOn_pow (by decide)
  have hf : Integrable (fun z : ℝ => Paper.sech (x + Real.sqrt d * z) ^ 2)
      SpinGlass.standardNormal :=
    integrable_affine_bdd (continuous_sech.pow 2) norm_sech_sq_le_one x (Real.sqrt d)
  have hf2 : Integrable (fun z : ℝ => (Paper.sech (x + Real.sqrt d * z) ^ 2) ^ 2)
      SpinGlass.standardNormal := by
    have hi := integrable_affine_bdd (f := fun y => Paper.sech y ^ 4)
      (continuous_sech.pow 4) norm_sech_fourth_le_one
      x (Real.sqrt d)
    convert hi using 1
    funext z
    ring_nf
  have hj := ConvexOn.map_integral_le (μ := SpinGlass.standardNormal)
    (f := fun z : ℝ => Paper.sech (x + Real.sqrt d * z) ^ 2)
    (g := fun t : ℝ => t ^ 2) (s := Set.univ) hconv (by fun_prop)
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hf hf2
  unfold SpinGlass.scalarGaussianHeat
  simpa only [Function.comp_apply, ← pow_mul, Nat.reduceMul] using hj

theorem main : SpinGlass.BP.CHEN.GaussianHeatSquareBound := by
  intro v d hv hd
  have hf2c : Continuous (fun y : ℝ => Paper.sech y ^ 2) := continuous_sech.pow 2
  have hf4c : Continuous (fun y : ℝ => Paper.sech y ^ 4) := continuous_sech.pow 4
  have hOuter := integral_mono
    (integrable_heat_sq_affine d 0 (Real.sqrt v))
    (integrable_heat_affine hf4c norm_sech_fourth_le_one d 0 (Real.sqrt v))
    (fun z => by simpa only [zero_add] using inner_jensen d (Real.sqrt v * z))
  have hIntegral :
      SpinGlass.scalarGaussianHeat
          (fun x => SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 2) d x ^ 2) v 0 ≤
        SpinGlass.scalarGaussianHeat
          (fun x => SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 4) d x) v 0 := by
    unfold SpinGlass.scalarGaussianHeat at hOuter ⊢
    simpa only [zero_add] using hOuter
  have hComp := heat_comp_add hf4c norm_sech_fourth_le_one hv hd
  calc
    SpinGlass.scalarGaussianHeat
        (fun x => SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 2) d x ^ 2) v 0
        ≤ SpinGlass.scalarGaussianHeat
          (fun x => SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 4) d x) v 0 := hIntegral
    _ = SpinGlass.scalarGaussianHeat (fun y => Paper.sech y ^ 4) (v + d) 0 := hComp

end

end SpinGlass.W.CHEN006
