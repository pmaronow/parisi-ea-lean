module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

def GaussianFinitePiStatement : Prop :=
  ∀ (I : Type) [Fintype I], (iid I).toMeasure = Measure.pi (fun _ : I => standard)

def GaussianRestrictionStatement : Prop :=
  ∀ (I : Type) (s : Finset I),
    Measurable (fun z : I → ℝ => s.restrict z) ∧
    (iid I).toMeasure.map (fun z => s.restrict z) = (iid s).toMeasure

def GaussianProductStatement : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (I : Type) [Fintype I] (g : I → ℝ → 𝕜),
    (∀ i, Integrable (g i) standard) →
    Integrable (fun z : I → ℝ => ∏ i, g i (z i)) (iid I).toMeasure ∧
    (∫ z : I → ℝ, ∏ i, g i (z i) ∂(iid I).toMeasure) = ∏ i, ∫ x, g i x ∂standard

def GaussianAbsExpStatement : Prop :=
  ∀ C : ℝ, Integrable (fun x => Real.exp (C * |x|)) standard

def GaussianEnvelopeStatement : Prop :=
  ∀ (I : Type) [Fintype I] (C : ℝ), Integrable (envelope (I := I) C) (iid I).toMeasure

def GaussianGrowthBoundStatement : Prop :=
  ∀ C x u v : ℝ, |u| + |v| ≤ Real.exp (C * (1 + |x|)) →
    let b := Real.exp C * Real.exp ((C + 1) * |x|)
    |u| ≤ b ∧ |v| ≤ b ∧ |x * u| ≤ b

def GaussianGrowthTransferStatement : Prop :=
  ∀ f g : ℝ → ℝ, ContDiff ℝ 1 f → Integrable g standard →
    (∀ x, |f x| ≤ g x ∧ |deriv f x| ≤ g x ∧ |x * f x| ≤ g x) →
    (∀ x, HasDerivAt f (deriv f x) x) ∧
    Integrable f standard ∧ Integrable (deriv f) standard ∧
    Integrable (fun x => x * f x) standard

def GaussianSteinAdapterStatement : Prop :=
  ∀ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) →
    Integrable f standard → Integrable g standard →
    Integrable (fun x => x * f x) standard →
    (∫ x, x * f x ∂standard) = ∫ x, g x ∂standard

def GaussianSteinDataStatement : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
    (∃ C : ℝ, 0 < C ∧ ∀ x, |f x| + |deriv f x| ≤ Real.exp (C * (1 + |x|))) →
    (∀ x, HasDerivAt f (deriv f x) x) ∧
    Integrable f standard ∧ Integrable (deriv f) standard ∧
    Integrable (fun x => x * f x) standard

def GaussianSteinStatement : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
    (∃ C : ℝ, 0 < C ∧ ∀ x, |f x| + |deriv f x| ≤ Real.exp (C * (1 + |x|))) →
    Integrable (fun x => x * f x) standard ∧ Integrable (deriv f) standard ∧
    (∫ x, x * f x ∂standard) = ∫ x, deriv f x ∂standard

end Parisi
