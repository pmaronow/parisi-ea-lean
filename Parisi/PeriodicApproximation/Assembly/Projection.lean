module

public import Parisi.PeriodicApproximation.Statements.Projection

@[expose] public section
namespace Parisi

theorem paWindowLift_of_image (hi : PaWindowImageStatement) (hm : PaReplicaMapStatement)
    (ht : PaWindowIntegralStatement) : PaWindowLiftStatement := by
  intro hr d L k A hinj
  have hi' := hi d L k A hinj
  refine ⟨fun i => (hi' i).1, fun f G => ?_⟩
  exact (ht hr d L k A (fun i => projectWindow L (A i)) G (hm d L).2.1
    ((hm d L).2.2 G) (fun i => (hi' i).2) f).2.2

theorem paAdmissible_of_image (hi : PaWindowImageStatement)
    (hs : PaImageSizesStatement) : PaAdmissibleStatement := by
  intro hg k A L ha hinj
  exact hs hg k A L ha fun d i => (hi d (L d) k (A d) (hinj d) i).1

end Parisi
