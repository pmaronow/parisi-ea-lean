module
public import Parisi.PoissonWeights.Statements.Forest

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory OAI.IsingPerceptron Parisi.Cascade

variable {r : ℕ}

private lemma measurable_joinForest_succ (i : Fin r) (β : Branches (i.val+1)) :
    Measurable fun p : Cloud × (ℕ → ℕ → Forest r) => joinForest r p.1 p.2 i.succ β := by
  show Measurable fun p : Cloud × (ℕ → ℕ → Forest r) =>
    p.2 (Nat.unpair (β 0)).1 (Nat.unpair (β 0)).2 i (Fin.tail β)
  exact (measurable_pi_apply (Fin.tail β)).comp ((measurable_pi_apply i).comp
    ((measurable_pi_apply (Nat.unpair (β 0)).2).comp
      ((measurable_pi_apply (Nat.unpair (β 0)).1).comp measurable_snd)))

private lemma measurable_joinForest_apply :
    ∀ (i : Fin (r+1)) (β : Branches i.val),
      Measurable fun p : Cloud × (ℕ → ℕ → Forest r) => joinForest r p.1 p.2 i β := by
  intro i
  induction i using Fin.cases with
  | zero =>
    intro β
    show Measurable fun p : Cloud × (ℕ → ℕ → Forest r) => p.1
    exact measurable_fst
  | succ i' =>
    intro β
    exact measurable_joinForest_succ i' β

private lemma measurable_joinForest :
    Measurable fun p : Cloud × (ℕ → ℕ → Forest r) => joinForest r p.1 p.2 :=
  Measurable.of_eval (fun i => Measurable.of_eval
    (fun β => measurable_joinForest_apply i β))

private lemma measurable_unpack_succ (ih : Measurable (unpack r)) :
    Measurable (unpack (r+1)) := by
  show Measurable fun t : LabeledTree (r+1) =>
    joinForest r t.1 (fun n k => unpack r (t.2 n k))
  have hG : Measurable fun t : LabeledTree (r+1) => fun n k => unpack r (t.2 n k) :=
    Measurable.of_eval (fun n => Measurable.of_eval (fun k =>
      ih.comp ((measurable_pi_apply k).comp ((measurable_pi_apply n).comp measurable_snd))))
  exact measurable_joinForest.comp (measurable_fst.prodMk hG)

public theorem UnpackMeasurable : Parisi.PoissonWeights.UnpackMeasurableStatement := by
  intro r
  induction r with
  | zero =>
    show Measurable fun _ : LabeledTree 0 => (fun i : Fin 0 => Fin.elim0 i : Forest 0)
    exact measurable_const
  | succ r ih => exact measurable_unpack_succ ih

end Parisi.PoissonWeights.Proofs
