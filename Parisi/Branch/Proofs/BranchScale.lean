module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory

private lemma scale_standard_gaussian {γ : ℝ} (hγ : 0 < γ) :
    (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt γ * x) = gaussianReal 0 γ.toNNReal := by
  rw [gaussianReal_map_const_mul]
  have h1 : Real.sqrt γ * 0 = 0 := mul_zero _
  have h2 : NNReal.mk (Real.sqrt γ ^ 2) (sq_nonneg _) * 1 = γ.toNNReal := by
    rw [mul_one]
    apply NNReal.eq
    show Real.sqrt γ ^ 2 = (γ.toNNReal : ℝ)
    rw [Real.sq_sqrt hγ.le, Real.coe_toNNReal _ hγ.le]
  rw [h1, h2]

private lemma eval_unit_standard :
    MeasurePreserving (fun z : Unit → ℝ => z ())
      (Measure.infinitePi fun _ : Unit => gaussianReal 0 1) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ : Unit => gaussianReal 0 1) ()

public theorem BranchScale : Parisi.BranchScaleStatement := by
  intro p
  have hmeas : Measurable (fun x : ℝ => Real.sqrt p.γ * x) :=
    measurable_const.mul measurable_id
  have hscale : MeasurePreserving (fun x : ℝ => Real.sqrt p.γ * x)
      (gaussianReal 0 1) (Parisi.Branch.gauss p) :=
    ⟨hmeas, scale_standard_gaussian p.hγ⟩
  exact hscale.comp eval_unit_standard

end Parisi.Branch.Proofs
