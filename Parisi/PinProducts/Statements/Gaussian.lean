module
public import Parisi.PinProducts.Statements.Base

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Parisi

def PPGExpTestStatement : Prop :=
  ∀ r : ℝ,
    let f := fun x : ℝ => Real.exp (r * x)
    ContDiff ℝ 1 f ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x, |f x| + |deriv f x| ≤ Real.exp (C * (1 + |x|))) ∧
    deriv f = (fun x => r * f x) ∧
    Integrable f standard ∧ (∫ x, f x ∂standard) = Real.exp (r ^ 2 / 2)

def PPGExpPairStatement : Prop :=
  ∀ r : ℝ,
    let f := fun x : ℝ => Real.exp (r * x)
    Integrable f standard ∧ (∫ x, f x ∂standard) = Real.exp (r ^ 2 / 2) ∧
    Integrable (fun x => x * f x) standard ∧
    (∫ x, x * f x ∂standard) = r * Real.exp (r ^ 2 / 2)

def PPGTiltFactorStatement : Prop :=
  PPGExpPairStatement → ∀ (p : Parameters) (d : Dim) (w : PP.Tag) (a : ℝ),
    let f := fun x => PP.factor p d w x * Real.exp (a * (Real.sqrt (PP.v p d) * x))
    Integrable f standard ∧ (∫ x, f x ∂standard) = PP.response p d w a

def PPGPowerTestStatement : Prop :=
  ∀ n : ℕ,
    let f := fun x : ℝ => x ^ n
    ContDiff ℝ 1 f ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x, |f x| + |deriv f x| ≤ Real.exp (C * (1 + |x|))) ∧
    deriv f = (fun x => (n : ℝ) * x ^ (n - 1))

def PPGPowerMomentStatement : Prop :=
  ∀ n : ℕ, Integrable (fun x => x ^ (n + 1)) standard ∧
    (∫ x, x ^ (n + 1) ∂standard) = (n : ℝ) * ∫ x, x ^ (n - 1) ∂standard

def PPGExpandFourthStatement : Prop :=
  PPGPowerMomentStatement → ∀ A B : ℝ,
    Integrable (fun x => (A + B * x) ^ 4) standard ∧
    (∫ x, (A + B * x) ^ 4 ∂standard) = A ^ 4 + 6 * A ^ 2 * B ^ 2 + 3 * B ^ 4

def PPGSlopeBoundStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (w : PP.Tag),
    |PP.intercept w| ≤ 1 ∧
    (PP.scaled (PP.v p d) w / PP.v p d * Real.sqrt (PP.v p d)) ^ 2 ≤
      (d.val : ℝ) / (2 * p.t)

def PPGPolynomialBoundStatement : Prop :=
  ∀ t : ℝ, 0 < t → ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : Dim) (A B : ℝ),
    |A| ≤ 1 → B ^ 2 ≤ (d.val : ℝ) / (2 * t) →
    A ^ 4 + 6 * A ^ 2 * B ^ 2 + 3 * B ^ 4 ≤ K * (d.val : ℝ) ^ 2

def PPGFourthFactorStatement : Prop :=
  ∀ p : Parameters, ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : Dim) (w : PP.Tag),
    Integrable (fun x => PP.factor p d w x ^ 4) standard ∧
    (∫ x, PP.factor p d w x ^ 4 ∂standard) ≤ K * (d.val : ℝ) ^ 2

def PPGCountFactorsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (H : ℝ),
    let q := fun c => ∫ x, PP.factor p d c x ^ 4 ∂standard
    (∀ c, Integrable (fun x => PP.factor p d c x ^ 4) standard ∧ q c ≤ H) →
    ∀ (I : Type) [Fintype I] (w : I → PP.Tag),
      0 ≤ (∏ i, q (w i)) ∧ (∏ i, q (w i)) ≤ H ^ PP.cost w

def PPGFourthRootStatement : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ (d : Dim), 1 ≤ Real.log d.val →
    ∀ (m : ℕ) (q : ℝ), 0 ≤ q → q ≤ (K * (d.val : ℝ) ^ 2) ^ m →
    Real.rpow q (1/4 : ℝ) ≤ Real.exp (C * (m : ℝ) * Real.log d.val)

def PPGIidStatement : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → ℝ → ℝ) (u : I → ℝ),
    (∀ i, Integrable (f i) standard ∧ (∫ x, f i x ∂standard) = u i) →
    Integrable (fun z : I → ℝ => ∏ i, f i (z i)) (iid I).toMeasure ∧
    (∫ z, ∏ i, f i (z i) ∂(iid I).toMeasure) = ∏ i, u i

def PPGTiltProductStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (I : Type) [Fintype I] (w : I → PP.Tag) (a : I → ℝ),
    Integrable (fun z => PP.weight p d w z * PP.tilt p d a z) (iid I).toMeasure ∧
    (∫ z, PP.weight p d w z * PP.tilt p d a z ∂(iid I).toMeasure) =
      ∏ c, PP.response p d (w c) (a c)

def PPGFourthProductStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ d : Dim, 1 ≤ Real.log d.val →
    ∀ (I : Type) [Fintype I] (w : I → PP.Tag),
      Integrable (fun z => PP.weight p d w z ^ 4) (iid I).toMeasure ∧
      Real.rpow (∫ z, PP.weight p d w z ^ 4 ∂(iid I).toMeasure) (1/4 : ℝ) ≤
        Real.exp (C * (PP.cost w : ℝ) * Real.log d.val)

def PPGProductStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ d : Dim, 1 ≤ Real.log d.val →
    ∀ (I : Type) [Fintype I] (w : I → PP.Tag),
      Measurable (PP.weight p d w) ∧
      Integrable (fun z => PP.weight p d w z ^ 4) (iid I).toMeasure ∧
      Real.rpow (∫ z, PP.weight p d w z ^ 4 ∂(iid I).toMeasure) (1/4 : ℝ) ≤
        Real.exp (C * (PP.cost w : ℝ) * Real.log d.val) ∧
      ∀ a : I → ℝ,
        Integrable (fun z => PP.weight p d w z * PP.tilt p d a z) (iid I).toMeasure ∧
        (∫ z, PP.weight p d w z * PP.tilt p d a z ∂(iid I).toMeasure) =
          ∏ c, PP.response p d (w c) (a c)

end Parisi
