module
public import Parisi.NearFull.Statements.Transfer

@[expose] public section
open MeasureTheory
namespace Parisi
open Local

theorem nfFree_of_factor (factor : nfFactorStatement) (transport : nfTransportStatement)
    (total : nfTotalStatement) (logs : nfLogSumStatement) : nfFreeStatement := by
  intro spin p U W V _ _ _ _ _ _ e A B h
  obtain ⟨hL, hR, hp⟩ := factor spin p U W V e A B h
  have hA := transport _ _ _ _ _ (nfLogZ p A) hL (spin.2.2.1 U p A).2.1
  have hW := transport _ _ _ _ _ (nfLogZ p (0 : Profile W)) hR (spin.2.2.1 W p 0).2.1
  rw [total spin p V B, total spin p U A, total spin p W 0,
    logs spin p U W V e A B (fun z => (hp z).1) hA.1 hW.1, hA.2, hW.2]

theorem nfPair_of_factor (factor : nfFactorStatement) (transport : nfTransportStatement)
    (marginal : nfMarginalStatement) (test : nfPairTestStatement) (pull : nfPairNoiseStatement) :
    nfPairStatement := by
  intro spin p U W V _ _ _ _ _ _ e A B h i j
  obtain ⟨hL, _, hp⟩ := factor spin p U W V e A B h
  have ta := test U i j
  have tb := test V (nfLeft e i) (nfLeft e j)
  have ha := pull p U A i j (spin.2.2.1 U p A).1 ta.1 (ta.2 _)
  have hb := pull p V B _ _ (spin.2.2.1 V p B).1 tb.1 (tb.2 _)
  have ht := transport _ _ _ _ _ (nfRealPair p A i j) hL ha.1
  rw [hb.2, ha.2, ← ht.2]
  apply integral_congr_ae
  exact ae_of_all _ fun z =>
    congrArg (fun x : ℝ => x ^ 2) (marginal U W V e _ _ _ (hp z).2.1 i j)

end Parisi
