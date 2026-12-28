module
public import Parisi.Typical.Statements.Geometry
import Mathlib.Tactic.Linarith

public section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts Typical

theorem typicalGramClosed_of_constraints (arrays : TypicalGramArraysStatement)
    (mass : TypicalConcentrationStatement) (perm : TypicalPermutationStatement) :
    TypicalGramClosedStatement := by
  intro C
  have h : IsClosed {P : Law (Overlaps C.val) | GramLaw P} :=
    (mass C.val _ (arrays C.val)).inter (perm C.val)
  exact (h.preimage continuous_fst).inter (h.preimage continuous_snd)

theorem typicalRowLimit_of_bound (bound : TypicalRowBoundStatement) :
    TypicalRowLimitStatement := by
  intro C D hD
  have hs : Tendsto (fun n => Real.sqrt (defect (D n).K)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hD.2.2.1.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun n => (bound (D n)).1) (fun n => (bound (D n)).2)

theorem typicalDiagonal_of_loss (rows : TypicalRowLimitStatement)
    (test : TypicalDiagTestStatement) (zero : TypicalDiagZeroStatement) :
    TypicalDiagonalStatement := by
  intro p C D Θ hD hv π hπ hsite x hx
  apply zero C.val (π x)
  intro a
  obtain ⟨hc, hn, ht⟩ := test C.val a
  apply hv (fun y => diagLoss a (π y)) (hc.comp hπ) (fun y => hn (π y)) _ x hx
  refine (rows C D hD).congr' (Eventually.of_forall fun n => ?_)
  apply congrArg mean
  funext i
  exact (ht _ _ ((hsite n i).mono fun _ h => h a)).symm

theorem typicalGeometry_of_profile (closed : TypicalClosedStatement)
    (support : TypicalSupportStatement) (gram : TypicalGramClosedStatement)
    (diag : TypicalDiagonalStatement) : TypicalGeometryStatement := by
  intro hp hw p C D Θ hD hΘ x hx
  have site := fun n => (hp p (D n).V (D n).K C (D n).valid (hD.1 n)).1
  have hg : GramLaw x.1 ∧ GramLaw x.2 :=
    closed hw p C D Θ hΘ _ (gram C)
      (fun n i => ⟨(site n i).1, (site n i).2.1⟩) hx
  have hd := diag p C D Θ hD (support hw p C D Θ hΘ)
  exact ⟨⟨hg.1, hd Prod.fst continuous_fst (fun n i => (site n i).2.2.1) x hx⟩,
    ⟨hg.2, hd Prod.snd continuous_snd (fun n i => (site n i).2.2.2.1) x hx⟩⟩

theorem typicalBounded_of_twoForm (form : TypicalTwoFormStatement) : TypicalBoundedStatement := by
  intro c P h
  refine (h.1.1.and h.2).mono fun R hR i j => ?_
  have hf := form c R hR.1 hR.2 i j
  constructor
  · linarith [hf 1]
  · linarith [hf (-1)]

theorem typicalUnit_of_bounded (bound : TypicalBoundedStatement) (clip : TypicalClipStatement)
    (arrays : TypicalGramArraysStatement) (back : TypicalReencloseStatement)
    (gram : TypicalReducedGramStatement) (perm : TypicalReducedPermStatement) :
    TypicalUnitStatement := by
  intro C P hP
  have hb := bound C.val P hP
  obtain ⟨hs, he, ve, vs⟩ := clip C
  obtain ⟨hg, hd⟩ := gram C P hP hb hs (arrays 1) vs
  exact ⟨⟨⟨hg, perm C.val P hP.1 hs⟩, hd⟩, back C P hb hs he ve vs⟩

end Parisi
