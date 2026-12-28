module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi Parisi.AuxPath Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma measurable_cons_left {j : ℕ} (y : Vec d L) :
    Measurable (fun w : Hist d L j => (Fin.cons y w : Hist d L (j+1))) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Fin.cons_zero]
    exact measurable_const
  · simp only [Fin.cons_succ]
    exact measurable_pi_apply k

private lemma allowed_tailPay {j : ℕ} {F : Pay d L (j+1)} {b : ℝ} (hF : allowed F b)
    (y : Vec d L) : allowed (tailPay F y) b := by
  refine ⟨hF.1, ?_, fun w σ => hF.2.2 _ σ⟩
  exact hF.2.1.comp (((measurable_cons_left y).comp measurable_fst).prodMk measurable_snd)

private lemma weight_cons_factor {H : Cube d L → ℝ} {s : ℝ} {j : ℕ} {x y : Vec d L}
    {F : Pay d L (j+1)}
    (hdens : ∀ (w : Hist d L j) (σ : Cube d L),
      Real.exp (logD H s (j+1) x (Fin.cons y w) σ) =
        coeff H s j x y * Real.exp (logD H s j (advance s x y) w σ))
    (w : Hist d L j) :
    weight H s (j+1) x F (Fin.cons y w) =
      coeff H s j x y * weight H s j (advance s x y) (tailPay F y) w := by
  unfold weight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hdens w σ]
  unfold tailPay
  ring

private lemma inner_fubini {H : Cube d L → ℝ} {s : ℝ} {j : ℕ} {x y : Vec d L}
    {F : Pay d L (j+1)} {b : ℝ} (hF : allowed F b) (hflat : flatAt H s j)
    (hdens : ∀ (w : Hist d L j) (σ : Cube d L),
      Real.exp (logD H s (j+1) x (Fin.cons y w) σ) =
        coeff H s j x y * Real.exp (logD H s j (advance s x y) w σ)) :
    ∫ w, weight H s (j+1) x F (Fin.cons y w) ∂(baseLaw d L j) =
      coeff H s j x y * walk H s j (advance s x y) (tailPay F y) := by
  have hfun : (fun w : Hist d L j => weight H s (j+1) x F (Fin.cons y w)) =
      fun w => coeff H s j x y * weight H s j (advance s x y) (tailPay F y) w :=
    funext fun w => weight_cons_factor hdens w
  rw [hfun, integral_const_mul]
  rw [((hflat (advance s x y)).2 (tailPay F y) b (allowed_tailPay hF y)).2]

public theorem auxPathFlatStep : Parisi.auxPathFlatStepStatement := by
  unfold Parisi.auxPathFlatStepStatement
  intro hcons hpos hdens hmeas hint d L hana H s j hj hflat hmass x
  refine ⟨hmass x, fun F b hF => ⟨?_, ?_⟩⟩
  · exact (hint hmeas d L hana H s (j+1) (Nat.succ_le_of_lt hj) x (hmass x) F b hF).1
  · have hI := (hint hmeas d L hana H s (j+1) (Nat.succ_le_of_lt hj) x (hmass x) F b hF).1
    have hmp := hcons d L j
    have : SFinite (baseLaw d L j) := by
      unfold baseLaw
      infer_instance
    have hC : Measurable (fun p : Vec d L × Hist d L j =>
        (Fin.cons p.1 p.2 : Hist d L (j+1))) := hmp.measurable
    have hmapI : Integrable (weight H s (j+1) x F)
        (Measure.map (fun p : Vec d L × Hist d L j => (Fin.cons p.1 p.2 : Hist d L (j+1)))
          ((iid (Torus d L)).toMeasure.prod (baseLaw d L j))) := by
      rw [hmp.map_eq]
      exact hI
    have hg : AEStronglyMeasurable (weight H s (j+1) x F)
        (Measure.map (fun p : Vec d L × Hist d L j => (Fin.cons p.1 p.2 : Hist d L (j+1)))
          ((iid (Torus d L)).toMeasure.prod (baseLaw d L j))) := by
      rw [hmp.map_eq]
      exact hI.aestronglyMeasurable
    have hIP : Integrable (fun p : Vec d L × Hist d L j =>
        weight H s (j+1) x F (Fin.cons p.1 p.2))
        ((iid (Torus d L)).toMeasure.prod (baseLaw d L j)) :=
      (integrable_map_measure hg hC.aemeasurable).1 hmapI
    have hmapEq : ∫ w, weight H s (j+1) x F w ∂(baseLaw d L (j+1)) =
        ∫ p, weight H s (j+1) x F (Fin.cons p.1 p.2)
          ∂((iid (Torus d L)).toMeasure.prod (baseLaw d L j)) := by
      have h := integral_map hC.aemeasurable hg
      rw [hmp.map_eq] at h
      exact h
    have key : ∫ p, weight H s (j+1) x F (Fin.cons p.1 p.2)
          ∂((iid (Torus d L)).toMeasure.prod (baseLaw d L j)) =
        ∫ y, coeff H s j x y * walk H s j (advance s x y) (tailPay F y)
          ∂(iid (Torus d L)).toMeasure := by
      rw [integral_prod _ hIP]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
        inner_fubini hF hflat (fun w σ => hdens hpos d L H s j x y w σ))
    rw [hmapEq, key]
    rfl

end Parisi.AuxPath.Proofs
