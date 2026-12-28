module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private instance stRoMu_isProb (d : Parisi.Dim) (L : Parisi.Side) :
    IsProbabilityMeasure (Parisi.ST.μ d L) :=
  show IsProbabilityMeasure ((Parisi.iid (Parisi.ST.Col d L)).toMeasure) from inferInstance

private lemma stRoMajorant_summand {d : Parisi.Dim} {L : Parisi.Side}
    {f : Parisi.ST.W d L → ℝ} (hf : Integrable f (Parisi.ST.μ d L)) :
    Integrable (fun x : Parisi.ST.RoPair d L => |f x.1| + |f x.2|)
      (Parisi.ST.roLaw d L) := by
  unfold Parisi.ST.roLaw
  exact (hf.abs.comp_fst (Parisi.ST.μ d L)).add (hf.abs.comp_snd (Parisi.ST.μ d L))

public theorem StRoMajorant : Parisi.StRoMajorantStatement := by
  unfold Parisi.StRoMajorantStatement
  intro d L a ha
  refine integrable_finsetSum Finset.univ (fun σ _ => ?_)
  exact stRoMajorant_summand (ha σ)

end Parisi.SingleTransfer.Proofs
