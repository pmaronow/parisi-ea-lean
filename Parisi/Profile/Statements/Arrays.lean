module
public import Parisi.Local.Profile
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

def profileSample {V : Type} (P : Ensemble V) : Measure (ℕ → Spin V) :=
  P.toMeasure.bind fun G => (replicas G).toMeasure

def profileArray {V : Type} [Fintype V] (C : Radius) (w : V → ℝ)
    (σ : ℕ → Spin V) : Overlaps C.val := fun a b => clip C (weighted w σ a b)

def profileReplicaMeasStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X], Measurable (replicas (X := X))

def profileOutsideSumStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (i : V),
    ValidProfile K → (∑ j : Outside i, K i j.val) = row K i

def profileArrayContinuousStatement : Prop :=
  ∀ (V : Type) [Fintype V] (C : Radius) (w : V → ℝ), Continuous (profileArray C w)

def profileArrayEntriesStatement : Prop :=
  ∀ (V : Type) [Fintype V] (C : Radius) (w : V → ℝ),
    (∀ x, 0 ≤ w x) → (∑ x, w x) ≤ C.val → ∀ σ a b,
      |weighted w σ a b| ≤ ∑ x, w x ∧
      (profileArray C w σ a b).val = weighted w σ a b ∧
      weighted w σ a a = ∑ x, w x

def profileArrayPointwiseStatement : Prop :=
  ∀ (V : Type) [Fintype V] (C : Radius) (w : V → ℝ),
    (∀ x, 0 ≤ w x) → (∑ x, w x) ≤ C.val → ∀ σ,
    Gram (profileArray C w σ) ∧ ∀ a, (profileArray C w σ a a).val = ∑ x, w x

def profileFlattenMapStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (P : Law X) (k : X → Law Y), Measurable k →
    (flatten (P.map k)).toMeasure = P.toMeasure.bind fun x => (k x).toMeasure

def profileMappedLawStatement : Prop :=
  ∀ (V : Type) [Fintype V] (C : Radius) (P : Ensemble V) (w : V → ℝ),
    Measurable (replicas (X := Spin V)) → Continuous (profileArray C w) →
    Measurable (fun G : Law (Spin V) => (replicas G).map (profileArray C w)) ∧
    (P.toMeasure.bind fun G => ((replicas G).map (profileArray C w)).toMeasure) =
      (profileSample P).map (profileArray C w)

def profileArrayMapStatement : Prop :=
  ∀ (V : Type) [Fintype V] (C : Radius) (P : Ensemble V) (w : V → ℝ),
    (overlapLaw C P w).toMeasure = (profileSample P).map (profileArray C w)

def profileSampleIntegralStatement : Prop :=
  ∀ (V : Type) [Fintype V] (P : Ensemble V), Measurable (replicas (X := Spin V)) →
    IsProbabilityMeasure (profileSample P) ∧
    ∀ F : (ℕ → Spin V) → ℝ, Continuous F →
      Integrable F (profileSample P) ∧
      Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure ∧
      (∫ σ, F σ ∂profileSample P) = average P F

def profileSamplePermStatement : Prop :=
  ∀ (V : Type) [Fintype V] (P : Ensemble V), Measurable (replicas (X := Spin V)) →
    ∀ e : Equiv.Perm ℕ, (profileSample P).map (fun σ i => σ (e i)) = profileSample P

def profileArrayPermStatement : Prop :=
  ∀ (V : Type) [Fintype V] (C : Radius) (P : Ensemble V) (w : V → ℝ),
    Continuous (profileArray C w) →
    (overlapLaw C P w).toMeasure = (profileSample P).map (profileArray C w) →
    (∀ e : Equiv.Perm ℕ, (profileSample P).map (fun σ i => σ (e i)) = profileSample P) →
    ∀ e : Equiv.Perm ℕ,
      (overlapLaw C P w).map (fun R i j => R (e i) (e j)) = overlapLaw C P w

def profileArraySupportStatement : Prop :=
  ∀ (V : Type) [Fintype V] (C : Radius) (P : Ensemble V) (w : V → ℝ),
    Continuous (profileArray C w) →
    (overlapLaw C P w).toMeasure = (profileSample P).map (profileArray C w) →
    ∀ᵐ R ∂(overlapLaw C P w).toMeasure, R ∈ Set.range (profileArray C w)

def profileLawFactsStatement : Prop :=
  ∀ (V : Type) [Fintype V] (C : Radius) (P : Ensemble V) (w : V → ℝ) (r : ℝ),
    (∀ x, 0 ≤ w x) → (∑ x, w x) = r → r ≤ C.val →
    GramLaw (overlapLaw C P w) ∧
    (∀ᵐ R ∂(overlapLaw C P w).toMeasure, ∀ a, (R a a).val = r) ∧
    ∀ f : C(Overlaps C.val, ℝ), (∫ R, f R ∂(overlapLaw C P w).toMeasure) =
      average P (fun σ => f (profileArray C w σ))

def profileSiteLawsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (C : Radius), ValidProfile K → row K i ≤ C.val →
    GramLaw (fullLaw p C K i) ∧ GramLaw (minusLaw p C K i) ∧
    (∀ᵐ R ∂(fullLaw p C K i).toMeasure, ∀ a, (R a a).val = row K i) ∧
    (∀ᵐ R ∂(minusLaw p C K i).toMeasure, ∀ a, (R a a).val = row K i) ∧
    ∀ f : C(Overlaps C.val, ℝ),
      (∫ R, f R ∂(fullLaw p C K i).toMeasure) =
        average (profileEnsemble p K) (fun σ => f (profileArray C (K i) σ)) ∧
      (∫ R, f R ∂(minusLaw p C K i).toMeasure) =
        average (profileEnsemble p (cavityProfile K i))
          (fun σ => f (profileArray C (fun x : Outside i => K i x.val) σ))

end Parisi
