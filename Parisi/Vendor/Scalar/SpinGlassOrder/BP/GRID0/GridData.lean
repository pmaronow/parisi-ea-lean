-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarTrialDensity
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.GRID0

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal

noncomputable section

abbrev Variances (V : Type) := (Bond V → ℝ) × ℝ × ℝ

def Variances.Feasible {V : Type} (v : Variances V) : Prop :=
  (∀ e, 0 ≤ v.1 e) ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2

def IsGrid (levels : List ℝ) : Prop :=
  levels.head? = some 0 ∧ levels.getLast? = some 1 ∧ levels.Pairwise (· < ·)

structure Trial (V : Type) where
  variances : Variances V
  law : OrderParameter
  levels : List ℝ

def Trial.Valid {V : Type} [Fintype V] (p : Trial V) : Prop :=
  1 ≤ Fintype.card V ∧ p.variances.Feasible ∧ IsTrialGrid p.law p.levels

def Trial.IsCell {V : Type} (p : Trial V) (l u : ℝ) : Prop :=
  0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ ∀ r ∈ p.levels, r ∉ Ioo l u

def Trial.refine {V : Type} (p : Trial V) (times : List ℝ) : Trial V :=
  { p with levels := (p.levels.toFinset ∪ times.toFinset).sort }

def Trial.energy {V : Type} [Fintype V] (p : Trial V) : ℝ :=
  finiteGridTrial p.variances.1 p.variances.2.1 p.variances.2.2 p.law p.levels

def Trial.minimizes {V : Type} [Fintype V] (p : Trial V) : Prop :=
  IsFiniteGridMinimizer p.variances.1 p.variances.2.1 p.variances.2.2 p.law p.levels

def gridMinimum {V : Type} [Fintype V] (v : Variances V) (levels : List ℝ) : ℝ :=
  sInf ((fun ν ↦ (Trial.mk v ν levels).energy) '' {ν | IsTrialGrid ν levels})

def Trial.tailAt {V : Type} (p : Trial V) (q : ℝ) : List ℝ :=
  p.levels.filter (fun r ↦ q < r)

def Trial.potential {V : Type} [Fintype V] (p : Trial V) (bonds : Bond V → ℝ)
    (q : ℝ) (x : V → ℝ) : ℝ :=
  finiteGridValue bonds p.variances.2.1 p.law (q :: p.tailAt q) x

def Trial.segment {V : Type} (p : Trial V) (q r : ℝ) : List ℝ :=
  if q = r then [q] else q :: p.levels.filter (fun t ↦ q < t ∧ t < r) ++ [r]

def tiltedStepLaw {V : Type} [Fintype V] (bonds : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (q r : ℝ) (tail : List ℝ) (x : V → ℝ) : Measure (V → ℝ) :=
  let next := finiteGridValue bonds c ν (r :: tail)
  let curr := finiteGridValue bonds c ν (q :: r :: tail) x
  let heat := (standardGaussianVector V).map (fun z i ↦ x i + Real.sqrt (c * (r - q)) * z i)
  heat.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (cumulative ν q * (next y - curr))))

def transitionLawAlong {V : Type} [Fintype V] (bonds : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (tail : List ℝ) : List ℝ → (V → ℝ) → Measure (V → ℝ)
  | q :: r :: rest, x =>
    (tiltedStepLaw bonds c ν q r (rest ++ tail) x).bind
      (transitionLawAlong bonds c ν tail (r :: rest))
  | _, x => Measure.dirac x

def Trial.transitionLaw {V : Type} [Fintype V] (p : Trial V) (bonds : Bond V → ℝ)
    (q r : ℝ) (x : V → ℝ) : Measure (V → ℝ) :=
  transitionLawAlong bonds p.variances.2.1 p.law (p.tailAt r) (p.segment q r) x

def Trial.transition {V : Type} [Fintype V] (p : Trial V) (bonds : Bond V → ℝ)
    (q r : ℝ) (x : V → ℝ) (f : (V → ℝ) → ℝ) : ℝ :=
  gridHistoryMean bonds p.variances.2.1 p.law (p.tailAt r) f (p.segment q r) x

def Trial.continuation {V : Type} [Fintype V] (p : Trial V) (bonds : Bond V → ℝ)
    (q : ℝ) (x : V → ℝ) (f : Config V → ℝ) : ℝ :=
  gridContinuationMean bonds p.variances.2.1 p.law f (q :: p.tailAt q) x

def Trial.expectAt {V : Type} [Fintype V] (p : Trial V) (q : ℝ)
    (f : (Bond V → ℝ) → (V → ℝ) → ℝ) : ℝ :=
  ∫ ω, gridHistoryMean (fun e ↦ ω (.inl e)) p.variances.2.1 p.law (p.tailAt q)
    (f (fun e ↦ ω (.inl e))) (p.levels.filter (fun r ↦ r < q) ++ [q]) (fieldValue ω)
      ∂gridDisorderLaw p.variances.1 p.variances.2.2

def Trial.replicaAt {V : Type} [Fintype V] (p : Trial V) (q : ℝ)
    (f : Config V → Config V → ℝ) : ℝ :=
  finiteGridReplicaMean p.variances.1 p.variances.2.1 p.variances.2.2 p.law p.levels q f

def Trial.replicaAverage {V : Type} [Fintype V] (p : Trial V)
    (f : ℝ → Config V → Config V → ℝ) : ℝ :=
  gridAverage p.variances.1 p.variances.2.1 p.variances.2.2 p.law p.levels f

def coordinatePartial {I : Type} (f : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  deriv (fun s ↦ f (Function.update x i s)) (x i)

def fieldHessian {V : Type} (f : (V → ℝ) → ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ coordinatePartial (fun y ↦ coordinatePartial f y i) x j

def fieldLaplacian {V : Type} [Fintype V] (f : (V → ℝ) → ℝ) (x : V → ℝ) : ℝ :=
  Matrix.trace (fieldHessian f x)

def Trial.magnetization {V : Type} [Fintype V] (p : Trial V)
    (bonds : Bond V → ℝ) (q : ℝ) (x : V → ℝ) : V → ℝ :=
  coordinatePartial (p.potential bonds q) x

def Trial.hessian {V : Type} [Fintype V] (p : Trial V)
    (bonds : Bond V → ℝ) (q : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  fieldHessian (p.potential bonds q) x

def Trial.covariance {V : Type} [Fintype V] (p : Trial V)
    (bonds : Bond V → ℝ) (q : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ p.continuation bonds q x (fun σ ↦ spin σ i * spin σ j) -
    p.continuation bonds q x (fun σ ↦ spin σ i) *
    p.continuation bonds q x (fun σ ↦ spin σ j)

def Trial.meanOverlap {V : Type} [Fintype V] (p : Trial V) (q : ℝ) : ℝ :=
  gridOverlapMean p.variances.1 p.variances.2.1 p.variances.2.2 p.law p.levels q

def Trial.meanHessianTrace {V : Type} [Fintype V] (p : Trial V) (q : ℝ) : ℝ :=
  p.expectAt q (fun b x ↦ Matrix.trace (p.hessian b q x)) / Fintype.card V

def Trial.overlapSlope {V : Type} [Fintype V] (p : Trial V) (q : ℝ) : ℝ :=
  p.variances.2.1 / Fintype.card V *
    p.expectAt q (fun b x ↦ Matrix.trace (p.hessian b q x * p.hessian b q x))

def IsTransitionTest {V : Type} [Fintype V] (l u : ℝ) (f dt : ℝ → (V → ℝ) → ℝ) : Prop :=
  (∀ r ∈ Icc l u, ContDiff ℝ 2 (f r) ∧
    ∀ x, HasDerivWithinAt (fun t ↦ f t x) (dt r x) (Icc l u) r) ∧
  ContinuousOn (fun z : ℝ × (V → ℝ) ↦
    (f z.1 z.2, dt z.1 z.2, coordinatePartial (f z.1) z.2, fieldHessian (f z.1) z.2)) (Icc l u ×ˢ univ) ∧
  ∃ C : ℝ, ∀ r ∈ Icc l u, ∀ x,
    |f r x| ≤ C ∧ |dt r x| ≤ C ∧
      (∀ i, |coordinatePartial (f r) x i| ≤ C) ∧ (∀ i j, |fieldHessian (f r) x i j| ≤ C)

def Trial.generator {V : Type} [Fintype V] (p : Trial V) (bonds : Bond V → ℝ)
    (a : ℝ) (f dt : ℝ → (V → ℝ) → ℝ) (r : ℝ) (x : V → ℝ) : ℝ :=
  dt r x + p.variances.2.1 / 2 * fieldLaplacian (f r) x +
    p.variances.2.1 * a * ∑ i, p.magnetization bonds r x i * coordinatePartial (f r) x i

def atom (ν : OrderParameter) (q : Icc (0 : ℝ) 1) : ℝ :=
  ((ν : Measure _) {q}).toReal

def mix (ν η : OrderParameter) (θ : ℝ) : OrderParameter :=
  if h : θ ∈ Icc (0 : ℝ) 1 then
    ⟨ENNReal.ofReal (1 - θ) • (ν : Measure _) + ENNReal.ofReal θ • (η : Measure _), ⟨by
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr h.2) h.1, sub_add_cancel, ENNReal.ofReal_one]⟩⟩
  else ν

def Trial.massVariationLowerTail {V : Type} [Fintype V] (p : Trial V) (q : ℝ) : ℝ :=
  ∫ r in q..1, p.meanOverlap r - r

abbrev Trial.Noise {V : Type} (p : Trial V) := Bond V ⊕ (Fin p.levels.length × V)

def Trial.rawBonds {V : Type} (p : Trial V) (z : p.Noise → ℝ) (e : Bond V) : ℝ :=
  Real.sqrt (p.variances.1 e) * z (.inl e)

def Trial.rawField {V : Type} [Fintype V] (p : Trial V) (z : p.Noise → ℝ)
    (q : ℝ) (i : V) : ℝ :=
  ∑ j : Fin p.levels.length,
    if p.levels[j] ≤ q then
      let variance := if j.val = 0 then p.variances.2.2
        else p.variances.2.1 * (p.levels[j] - (p.levels[j.val - 1]?).getD 0)
      Real.sqrt variance * z (.inr (j, i))
    else 0

def Trial.pathWeight {V : Type} [Fintype V] (p : Trial V)
    (z : p.Noise → ℝ) (σ : Config V) : ℝ :=
  let b := p.rawBonds z
  let U (q : ℝ) := p.potential b q (p.rawField z q)
  let ω := Sum.elim b (p.rawField z 1)
  (∏ j : Fin p.levels.length,
    if j.val = 0 then 1 else
      let q := (p.levels[j.val - 1]?).getD 0
      Real.exp (cumulative p.law q * (U p.levels[j] - U q))) *
    (Real.exp (finiteExponent ω σ) / finitePartition ω)

def Trial.pathLaw {V : Type} [Fintype V] (p : Trial V) : Measure ((p.Noise → ℝ) × Config V) :=
  ((standardGaussianVector p.Noise).prod Measure.count).withDensity
    (fun zσ ↦ ENNReal.ofReal (p.pathWeight zσ.1 zσ.2))

def Trial.observationLaw {V : Type} [Fintype V] (p : Trial V) (times : List ℝ) :
    Measure ((Bond V → ℝ) × (Fin times.length → V → ℝ) × Config V) :=
  p.pathLaw.map (fun zσ ↦ (p.rawBonds zσ.1, fun j ↦ p.rawField zσ.1 times[j], zσ.2))

def Trial.posteriorTest {V : Type} [Fintype V] (p : Trial V) (w : V → ℝ)
    (q : ℝ) (z : p.Noise → ℝ) (σ : Config V) : ℝ :=
  let m := p.magnetization (p.rawBonds z) q (p.rawField z q)
  ∑ i, w i * (spin σ i * m i - (m i) ^ 2 / 2)

def Trial.bondSlope {V : Type} [Fintype V] (p : Trial V) (d : Bond V → ℝ) : ℝ :=
  (∑ e, d e * (1 - p.replicaAverage (fun _ σ τ ↦
     gridSiteOverlap σ τ e.val.out.1 * gridSiteOverlap σ τ e.val.out.2))) / (2 * Fintype.card V)

def Trial.auxiliarySlope {V : Type} [Fintype V] (p : Trial V) : ℝ :=
  (1 - 2 * (∫ q : Icc (0 : ℝ) 1, (q : ℝ) * p.meanOverlap q ∂(p.law : Measure _)) +
    overlapMoment p.law 2) / 4

def Trial.fieldSlope {V : Type} [Fintype V] (p : Trial V) : ℝ :=
  (1 - (∫ q : Icc (0 : ℝ) 1, p.meanOverlap q ∂(p.law : Measure _))) / 2

def gridMesh : List ℝ → ℝ
  | q :: r :: rest => max (r - q) (gridMesh (r :: rest))
  | _ => 0

def scalarMinimum (t γ : ℝ) (levels : List ℝ) : ℝ :=
  sInf ((fun ν ↦ gridFunctional t γ ν levels) '' {ν | IsTrialGrid ν levels})

def IsScalarGridMinimizer (t γ : ℝ) (ν : OrderParameter) (levels : List ℝ) : Prop :=
  IsTrialGrid ν levels ∧ ∀ η, IsTrialGrid η levels →
    gridFunctional t γ ν levels ≤ gridFunctional t γ η levels

end
end SpinGlass.BP.GRID0
