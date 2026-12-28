module
public import Parisi.Quenched.Statements.Transfer

public section
open MeasureTheory Filter
namespace Parisi

theorem quenchedPush_of_map (push : QuenchedMapStatement)
    (spaces : QuenchedTupleSpaceStatement) : QuenchedPushStatement := by
  intro rep weak V _ P k A g hg
  have : BorelSpace (Fin k → Law Signed) := (spaces weak k).1
  have : CompactSpace (Fin k → Law Signed) := (spaces weak k).2
  have hc : Measurable (fun (G : Law (Spin V)) i => conditional (A i) G) :=
    measurable_pi_iff.mpr fun i => (rep.2.2.2.1 V (A i)).2.1
  exact ⟨hc, push _ _ P _ g hc hg⟩

theorem quenchedDiagMap_of_map (push : QuenchedMapStatement)
    (spaces : QuenchedTupleSpaceStatement) : QuenchedDiagMapStatement := by
  intro weak k Q g hg
  have : BorelSpace (Fin k → Law Signed) := (spaces weak k).1
  have : CompactSpace (Fin k → Law Signed) := (spaces weak k).2
  exact push _ _ Q (fun ν (_ : Fin k) => ν) g
    (measurable_pi_iff.mpr fun _ => measurable_id) hg

theorem quenchedObserved_of_fixed (fixed : QuenchedFixedStatement)
    (push : QuenchedPushStatement) (eval : QuenchedEvalTestStatement) :
    QuenchedObservedStatement := by
  intro rep weak V _ P k n A j f
  have hp := push rep weak V P k A _ (eval k n j f).2
  have he := funext fun G => (fixed rep V G k n A j f).2
  refine ⟨fun G => (fixed rep V G k n A j f).1, ?_, hp.2.1, ?_⟩
  · rw [he]
    exact hp.2.2.1
  · unfold average
    rw [he]
    exact hp.2.2.2.symm

theorem quenchedDiagonal_of_map (push : QuenchedMapStatement)
    (diagMap : QuenchedDiagMapStatement) (arr : QuenchedArrayTestStatement)
    (eval : QuenchedEvalTestStatement) : QuenchedDiagonalStatement := by
  intro weak k n j f Λ Q pairs
  have ha := push _ _ Λ (fun R (_ : Fin k) => R) _
    (measurable_pi_iff.mpr fun _ => measurable_id) (arr k n j f)
  have hm := diagMap weak k Q _ (eval k n j f).2
  refine ⟨ha.1, hm.1, ha.2.1, hm.2.1, ha.2.2.trans ?_⟩
  exact (pairs n f).symm.trans hm.2.2.symm

theorem quenchedMoments_of_observed (observed : QuenchedObservedStatement)
    (diag : QuenchedDiagonalStatement) (arr : QuenchedArrayTestStatement) :
    QuenchedMomentsStatement := by
  intro rep weak S _ P k A Λ Q pairs joint n j f
  have hd := (diag weak k n j f Λ Q pairs).2.2.2.2
  rw [← hd]
  have ht := joint ⟨quenchedArrayTest j f, arr k n j f⟩
  exact ht.congr fun d => (observed rep weak (S d) (P d) k n (A d) j f).2.2.2

theorem quenchedWeak_of_push (push : QuenchedPushStatement) (diagMap : QuenchedDiagMapStatement) :
    QuenchedWeakStatement := by
  intro rep weak S _ P k A Q moments
  refine ⟨fun g => ⟨(diagMap weak k Q g g.continuous).1, fun d =>
    (push rep weak (S d) (P d) k (A d) g g.continuous).2.2.1⟩, ?_⟩
  intro g
  have ht := (weak.2.2.1 k (fun d => conditionalJoint (A d) (P d))
    (diagLaw k Q)).mpr moments g
  exact ht.congr fun d => (push rep weak (S d) (P d) k (A d) g g.continuous).2.2.2

end Parisi
