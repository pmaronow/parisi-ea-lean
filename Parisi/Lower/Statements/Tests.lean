module
public import Parisi.Local.Profile
public import Parisi.Cascade.Defs

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Cascade

def LowerOrderIntegralStatement : Prop :=
  ∀ (Y : Law OrderLaw) (g : OrderLaw → ℝ), Continuous g → Integrable g Y.toMeasure

def LowerDeletedSiteStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (S : System), (∀ i, row S.K i ≤ C.val) →
    ∀ i, GramLaw (minusLaw p C S.K i) ∧
      siteI p S.K i = cavityI p (minusLaw p C S.K i)

def LowerSquareTestStatement : Prop :=
  ∀ C : Radius, Continuous (secondTest C) ∧
    ∀ P : Law (Overlaps C.val), Integrable (fun R => (R 0 1).val ^ 2) P.toMeasure

def LowerSquareInclusionStatement : Prop :=
  ∀ (C : Radius) (P : Law Arr), IsClosedEmbedding (enclose C) →
    (∀ (R : Arr) (i j : ℕ), (enclose C R i j).val = (R i j).val) →
      secondTest C (P.map (enclose C)) = ∫ R, (R 0 1).val ^ 2 ∂P.toMeasure

def LowerSquareMarginalStatement : Prop :=
  ∀ (ν : OrderLaw) (P : Law Arr), P.map (fun R => R 0 1) = onSigned ν →
    Integrable (fun q => q.val ^ 2) ν.toMeasure ∧
    (∫ R, (R 0 1).val ^ 2 ∂P.toMeasure) = moment ν 2

def LowerEnclosedSquareStatement : Prop :=
  ∀ (C : Radius) (ν : OrderLaw), secondTest C (enclosed C ν) = moment ν 2

def LowerMomentIntegralStatement : Prop :=
  ∀ Y : Law OrderLaw, Integrable (fun ν => moment ν 2) Y.toMeasure

end Parisi
