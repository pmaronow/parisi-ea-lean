module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local

def LowerDeletedTestStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (h : ℝ),
    ∃ f : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ),
      (∀ S : System, (∀ i, row S.K i ≤ C.val) →
        mean (fun i => f (fullLaw p C S.K i, minusLaw p C S.K i)) = barI p S.K h) ∧
      (∀ ν, f (enclosed C ν, enclosed C ν) = phi p ν h) ∧
      ∀ Y : Law OrderLaw, Integrable (fun ν => phi p ν h) Y.toMeasure

def LowerPointwiseStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ Y : Law OrderLaw, convergesToMixture p C D Y → ∀ h,
      Tendsto (fun n => barI p (D n).K h) atTop (𝓝 (mixI p Y h))

def LowerSecondLimitStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ Y : Law OrderLaw, convergesToMixture p C D Y →
      Integrable (fun ν => moment ν 2) Y.toMeasure ∧
      Tendsto (fun n => second p (D n).K) atTop (𝓝 (∫ ν, moment ν 2 ∂Y.toMeasure))

def LowerFieldLimitStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ Y : Law OrderLaw, convergesToMixture p C D Y →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop,
        ∀ h ∈ Icc (-R) R, |barI p (D n).K h - mixI p Y h| ≤ ε) ∧
      Integrable (mixI p Y) (gaussianReal 0 p.γ.toNNReal) ∧
      Tendsto (fun n => atField p (barI p (D n).K)) atTop (𝓝 (atField p (mixI p Y)))

def LowerValueStatement : Prop :=
  ∀ (p : Parameters) (Y : Law OrderLaw),
    Integrable (functional p) Y.toMeasure ∧
    (∫ ν, functional p ν ∂Y.toMeasure) =
      atField p (mixI p Y) - p.t / 4 * (1 - ∫ ν, moment ν 2 ∂Y.toMeasure)

def LowerExpansionStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ Y : Law OrderLaw, convergesToMixture p C D Y →
      Tendsto (fun n => increment p (D n).K -
        p.t / 4 * (first p (D n).K - second p (D n).K)) atTop
        (𝓝 (∫ ν, functional p ν ∂Y.toMeasure))

def LowerEventualStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, optimum p - ε ≤ increment p (D n).K

end Parisi
