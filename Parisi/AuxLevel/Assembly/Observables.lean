module
public import Parisi.AuxLevel.Statements.Observables

@[expose] public section
namespace Parisi
open Spatial

theorem alIntegrals_of_vectors (hr : ALRegularStatement) (ht : ALTestsStatement)
    (hi : ALProductSmallStatement) (hn : ALPsiNormStatement) (hv : ALPsiVecStatement)
    (hd : ALIncrementVecStatement) (he : ALEdgeVecStatement) (ha : ALTraceRowStatement)
    (ho : ALTraceOrderStatement) (hc : ALCovSmallStatement) (hh : ALHessSmallStatement) :
    ALIntegralsStatement := by
  intro hm p d L hp hs
  have h := hr hm p d L hp
  have test := ht hm p d L hp h
  have v := fun j hj => hv p d L h j hj (hn p d L hp hs j hj)
  have w := hd d L hs
  have sq : ∀ F : ALInput d L → Vec d L, alVecBound F → alSmall (fun z => sizeSq (F z)) := by
    intro F hF
    simpa only [sizeSq, ip, sq] using hi d L F F hF hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ
    simpa only [alLog, mul_one] using ((hp.1 1 ⟨zero_le_one, le_rfl⟩).2 σ).2.2
  · intro j hj
    exact test _ (fun σ => sq _ (v j hj σ))
  · intro j hj k hk
    exact test _ (fun σ => hi d L _ _ (v j hj σ) (v k hk σ))
  · intro j hj k
    exact test _ (fun σ => hi d L _ _ (v j hj σ) (w k σ))
  · intro k
    exact test _ (fun σ => sq _ (w k σ))
  · intro k hk
    exact test _ (hh p d L h k hk)
  · intro k hk
    exact test _ (hc p d L hp h (ho p d L hp (ha d L hs)) k hk)
  · intro j hj
    exact test _ (fun _ => sq _ (he p d L hp h j hj))

end Parisi
