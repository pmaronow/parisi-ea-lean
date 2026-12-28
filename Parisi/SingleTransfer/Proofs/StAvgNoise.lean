module
public import Parisi.SingleTransfer.Statements.Endpoints

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

private lemma treeLaw_isProb (d : Dim) (L : Side) :
    IsProbabilityMeasure (Parisi.Spatial.treeLaw d L) := by
  unfold Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private lemma ambient_fst_map (d : Dim) (L : Side) :
    (Parisi.Spatial.ambient d L).map Prod.fst = Parisi.ST.μ d L := by
  have := treeLaw_isProb d L
  unfold Parisi.Spatial.ambient Parisi.ST.μ
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma weighted_sum_collapse (p : Parisi.Parameters) (d : Dim) (L : Side) (s : ℝ)
    (u : Parisi.ST.W d L → ℝ)
    (hnorm : ∀ e : Parisi.Spatial.Env d L, ∑ σ, Parisi.ST.wt p s e σ = 1)
    (e : Parisi.Spatial.Env d L) :
    ∑ σ, Parisi.ST.wt p s e σ * u e.1 = u e.1 := by
  rw [← Finset.sum_mul, hnorm e, one_mul]

public theorem StAvgNoise : Parisi.StAvgNoiseStatement := by
  intro p d L s u hu _ hnorm
  have hfun : (fun e : Parisi.Spatial.Env d L => ∑ σ, Parisi.ST.wt p s e σ * u e.1)
      = fun e => u e.1 := funext (weighted_sum_collapse p d L s u hnorm)
  show ∫ e, ∑ σ, Parisi.ST.wt p s e σ * u e.1 ∂(Parisi.Spatial.ambient d L)
    = ∫ w, u w ∂(Parisi.ST.μ d L)
  rw [hfun, ← ambient_fst_map d L,
    integral_map measurable_fst.aemeasurable hu.aestronglyMeasurable]

end Parisi.SingleTransfer.Proofs
