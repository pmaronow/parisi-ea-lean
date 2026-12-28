module
public import Parisi.ComparisonRecursion.Statements.Expect

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Spatial Contracts

theorem crLaws_of_integrability (hf : CRFactorStatement) (hi : CRIidStatement)
    (hint : CRIntegrableStatement) (ha : CRAlgebraStatement) : CRLawsStatement := by
  intro p d L h
  have h' := hint hf hi p d L h
  exact ⟨h', ha p d L h'⟩

theorem crBase_of_laws (hl : CRLawsStatement) (hs : CRSupremumStatement)
    (hc : CRLocalStatement) : CRBaseStatement := by
  intro ha p d L
  obtain ⟨hI, hE⟩ := hl p d L (ha p d L)
  have e (B : Finset (Torus d L)) (i : System) : CRLaw (expect p i B) :=
    hE (torusK d L) i B
  have s (B : Finset (Torus d L)) := hs p d L B (e B)
  refine ⟨ha p d L, hI, hE, ?_, s, fun B => hc p d L B (e B) (s B).1⟩
  intro i
  unfold g expect markedAverage
  exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

end Parisi
