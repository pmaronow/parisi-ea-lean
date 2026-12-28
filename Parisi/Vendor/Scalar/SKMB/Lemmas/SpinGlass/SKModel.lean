-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SKMB.Lemmas.SpinGlass.Defs
public import Parisi.Vendor.Scalar.SKMB.Lemmas.SpinGlass.Gaussian_IBP_Hilbert

@[expose] public section

open MeasureTheory ProbabilityTheory Real BigOperators Filter Topology
open PhysLean.Probability.GaussianIBP

namespace SKMB.SpinGlass

universe u

variable {Ω : Type u} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]

variable (N : ℕ)

noncomputable def partition_function (H : EnergySpace N) : ℝ := Z N H

noncomputable def gibbs_average (H : EnergySpace N) (f : Config N → ℝ) : ℝ :=
  ∑ σ, gibbs_pmf N H σ * f σ

structure SKDisorder (β h : ℝ) where

  U : Ω → EnergySpace N

  hU : IsGaussianHilbert.{u, 0, 0} U

  cov_eq : ∀ σ τ, inner ℝ ((covOp (g := U) hU)
    (std_basis N σ)) (std_basis N τ) =  sk_cov_kernel N β σ τ

structure SimpleDisorder (β q : ℝ) where

  V : Ω → EnergySpace N

  hV : IsGaussianHilbert.{u, 0, 0} V

  cov_eq : ∀ σ τ, inner ℝ ((covOp (g := V) hV) (std_basis N σ))
    (std_basis N τ) = simple_cov_kernel N β (fun x => q * x) σ τ

end SKMB.SpinGlass
