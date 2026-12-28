-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.REMP.Statements
public import Parisi.Vendor.Scalar.SKMB.Paper.Hyperbolic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.CHEN

open MeasureTheory Set

noncomputable section

def diracGridTrial (t γ : ℝ) (q : Icc (0 : ℝ) 1) : GRID0.Trial Unit :=
  ⟨(fun _ ↦ 0, t, γ), orderDirac q, [0, (q : ℝ), 1]⟩

def ParisiMixtureConvex : Prop :=
  ∀ (t γ : ℝ), 0 < t → 0 ≤ γ → ∀ (Φ : OrderParameter → ℝ), IsParisiFunctional t γ Φ →
    ∀ (μ ν : OrderParameter), ConvexOn ℝ (Icc (0 : ℝ) 1) (fun θ ↦ Φ (GRID0.mix μ ν θ))

def DiracCellPotentials : Prop :=
  ∀ (t γ : ℝ), 0 < t → ∀ (q : Icc (0 : ℝ) 1), (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
    let p := diracGridTrial t γ q
    (∀ s ∈ Icc (0 : ℝ) (q : ℝ), ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
      p.potential b s x =
        scalarGaussianHeat WIT.terminal (t * ((q : ℝ) - s)) (x ()) + t * (1 - (q : ℝ)) / 2) ∧
    (∀ s ∈ Icc (q : ℝ) 1, ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
      p.potential b s x = WIT.terminal (x ()) + t * (1 - s) / 2)

def DiracSpatialDerivatives : Prop :=
  DiracCellPotentials →
  ∀ (t γ : ℝ), 0 < t → ∀ (q : Icc (0 : ℝ) 1), (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
    let p := diracGridTrial t γ q
    (∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
      p.magnetization b q x () = Real.tanh (x ())) ∧
    (∀ s ∈ Icc (0 : ℝ) (q : ℝ), ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
      p.hessian b s x () () =
        scalarGaussianHeat (fun y ↦ Paper.sech y ^ 2) (t * ((q : ℝ) - s)) (x ())) ∧
    (∀ s ∈ Icc (q : ℝ) 1, ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ),
      p.hessian b s x () () = Paper.sech (x ()) ^ 2)

def DiracLeftFieldAverage : Prop :=
  ∀ (t γ : ℝ), 0 < t → 0 ≤ γ →
    ∀ (q : Icc (0 : ℝ) 1), (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
    ∀ s ∈ Icc (0 : ℝ) (q : ℝ), ∀ (f : ℝ → ℝ), Measurable f →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      (diracGridTrial t γ q).expectAt s (fun _ x ↦ f (x ())) =
        scalarGaussianHeat f (γ + t * s) 0

def DiracRightTransition : Prop :=
  DiracCellPotentials →
  ∀ (t γ : ℝ), 0 < t → ∀ (q : Icc (0 : ℝ) 1), (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
    ∀ s ∈ Icc (q : ℝ) 1, ∀ (b : Bond Unit → ℝ) (x : Unit → ℝ)
      (f : ℝ → ℝ), Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      (diracGridTrial t γ q).transition b q s x (fun y ↦ f (y ())) =
        Paper.doobOperator (t * (s - (q : ℝ))).toNNReal f (x ())

def GaussianHeatSquareBound : Prop :=
  ∀ (v d : ℝ), 0 ≤ v → 0 ≤ d →
    scalarGaussianHeat (fun x ↦ scalarGaussianHeat (fun y ↦ Paper.sech y ^ 2) d x ^ 2) v 0 ≤
      scalarGaussianHeat (fun y ↦ Paper.sech y ^ 4) (v + d) 0

def CoshTiltFourthMomentBound : Prop :=
  ∀ (d : ℝ), 0 ≤ d → ∀ x : ℝ,
    Paper.doobOperator d.toNNReal (fun y ↦ Paper.sech y ^ 4) x ≤
      scalarGaussianHeat (fun y ↦ Paper.sech y ^ 4) d x

def CenteredDoobFourthMomentBound : Prop :=
  CoshTiltFourthMomentBound →
  ∀ (v d : ℝ), 0 ≤ v → 0 ≤ d →
    WIT.averagedDoob v d (fun y ↦ Paper.sech y ^ 4) ≤
      scalarGaussianHeat (fun y ↦ Paper.sech y ^ 4) v 0

def Sufficiency : Prop :=
  ∀ (t γ : ℝ), 0 < t → 0 < γ →
    ∀ (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1),
      q = WIT.tanhSquareAverage (γ + t * q) →
      t * pointMassStabilityIntegral t γ q ≤ 1 →
      ∀ (Φ : OrderParameter → ℝ) (μ : OrderParameter), IsParisiPair t γ Φ μ →
        μ = orderDirac ⟨q, Ioo_subset_Icc_self hq⟩

def Criterion : Prop :=
  REMP.ReplicaSymmetricFixedPoint ∧
  ∀ (t γ : ℝ), 0 < t → 0 < γ → ∀ qRS ∈ Ioo (0 : ℝ) 1,
    qRS = WIT.tanhSquareAverage (γ + t * qRS) →
    ∀ (Φ : OrderParameter → ℝ) (μ : OrderParameter), IsParisiPair t γ Φ μ →
      ((∃ r : Icc (0 : ℝ) 1, μ = orderDirac r) ↔
        t * pointMassStabilityIntegral t γ qRS ≤ 1) ∧
      (0 < overlapVariance μ ↔ 1 < t * pointMassStabilityIntegral t γ qRS)

def Target : Prop :=
  Sufficiency ∧ Criterion

end
end SpinGlass.BP.CHEN
