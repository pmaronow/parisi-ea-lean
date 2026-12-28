module
public import Parisi.Local.Profile
public import Parisi.Cascade.Defs

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Cascade

def LowerGramClosedStatement : Prop :=
  ∀ C : Radius, IsClosed {R : Overlaps C.val | Gram R}

def LowerCarrierClosedStatement : Prop :=
  ∀ (C : Radius) (s : Set (Overlaps C.val)), IsClosed s →
    IsClosed {P : Law (Overlaps C.val) | ∀ᵐ R ∂P.toMeasure, R ∈ s}

def LowerInvariantClosedStatement : Prop :=
  ∀ C : Radius, IsClosed {P : Law (Overlaps C.val) |
    ∀ e : Equiv.Perm ℕ, P.map (fun R i j => R (e i) (e j)) = P}

def LowerLocusStatement : Prop :=
  ∀ C : Radius, IsClosed {P : Law (Overlaps C.val) | GramLaw P}

def LowerExtendTestStatement : Prop :=
  ∀ (C : Radius) (g : Law (Overlaps C.val) → ℝ),
    IsClosed {P : Law (Overlaps C.val) | GramLaw P} →
    ContinuousOn g {P | GramLaw P} →
    ∃ f : C(Law (Overlaps C.val), ℝ), ∀ P, GramLaw P → f P = g P

def LowerCavityExtensionStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (h : ℝ),
    ∃ f : C(Law (Overlaps C.val), ℝ), ∀ P, GramLaw P → f P = cavityI p P h

def LowerInclusionStatement : Prop :=
  ∀ C : Radius, IsClosedEmbedding (enclose C) ∧
    ∀ (R : Arr) (i j : ℕ), (enclose C R i j).val = (R i j).val

def LowerGramImageStatement : Prop :=
  ∀ (C : Radius) (P : Law Arr), Measurable (enclose C) →
    (∀ (R : Arr) (i j : ℕ), (enclose C R i j).val = (R i j).val) →
    IsClosed {R : Overlaps C.val | Gram R} →
    (∀ᵐ R ∂P.toMeasure, Gram R) →
    ∀ᵐ R ∂(P.map (enclose C)).toMeasure, Gram R

def LowerInvariantImageStatement : Prop :=
  ∀ (C : Radius) (P : Law Arr), Measurable (enclose C) →
    (∀ e : Equiv.Perm ℕ, P.map (fun R i j => R (e i) (e j)) = P) →
    ∀ e : Equiv.Perm ℕ,
      (P.map (enclose C)).map (fun R i j => R (e i) (e j)) = P.map (enclose C)

def LowerEnclosedGramStatement : Prop :=
  ∀ (C : Radius) (ν : OrderLaw), GramLaw (rpc ν) ∧ GramLaw (enclosed C ν)

end Parisi
