module
public import Parisi.SingleTransfer.Statements.Symmetry

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.Spatial Parisi.ST MeasureTheory

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem noisePart_jointMap (R : W d L → W d L) (U : Vec d L → Vec d L)
    (z : Inputs d L → ℝ) :
    noisePart (jointMap R U z) = R (noisePart z) :=
  rfl

private theorem integrand_eq (p : Parisi.Parameters) (s : ℝ)
    (R : W d L → W d L) (U : Vec d L → Vec d L) (q : X d L → X d L)
    (hq : Function.Bijective q)
    (hlog : ∀ z σ, pathLog p s (jointMap R U z) (q σ) = pathLog p s z σ)
    (f : Obs d L) (z : Inputs d L → ℝ) :
    ∑ σ, Real.exp (pathLog p s z σ) * liftObs (fun w σ' => f (R w) (q σ')) z σ =
      ∑ σ, Real.exp (pathLog p s (jointMap R U z) σ) * liftObs f (jointMap R U z) σ := by
  have hsum :
      ∑ σ, Real.exp (pathLog p s (jointMap R U z) σ) * liftObs f (jointMap R U z) σ =
        ∑ σ, Real.exp (pathLog p s (jointMap R U z) (q σ)) *
          liftObs f (jointMap R U z) (q σ) :=
    (Equiv.sum_comp (Equiv.ofBijective q hq)
      (fun σ => Real.exp (pathLog p s (jointMap R U z) σ) *
        liftObs f (jointMap R U z) σ)).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hlog z σ]
  rfl

public theorem StMoveMean : Parisi.StMoveMeanStatement := by
  intro p d L _hp s _hs R U q hPS f _hm _hb
  obtain ⟨⟨hmp, hemb⟩, hq, hlog⟩ := hPS
  unfold pathMean
  refine Eq.trans ?_
    (hmp.integral_comp hemb
      (fun z => ∑ σ, Real.exp (pathLog p s z σ) * liftObs f z σ))
  congr 1
  funext z
  exact integrand_eq p s R U q hq hlog f z

end Parisi.SingleTransfer.Proofs
