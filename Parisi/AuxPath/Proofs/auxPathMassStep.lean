module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Spatial

private theorem measurable_comp_aux {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : β → γ} {f : α → β} (hg : Measurable g) (hf : Measurable f) :
    Measurable (fun a => g (f a)) :=
  hg.comp hf

private theorem integrable_map_aux {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {g : β → ℝ} {f : α → β} (hf : Measurable f)
    (hg : AEStronglyMeasurable g (μ.map f)) (h : Integrable (fun a => g (f a)) μ) :
    Integrable g (μ.map f) :=
  (integrable_map_measure hg hf.aemeasurable).2 h

private theorem weight_one_nonneg {d : Dim} {L : Side} {j : ℕ} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (w : Hist d L j) :
    0 ≤ weight H s j x (fun _ _ => (1 : ℝ)) w := by
  simp only [weight, mul_one]
  exact Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le

private theorem coeff_pos_aux {d : Dim} {L : Side} {j : ℕ} (H : Cube d L → ℝ) (s : ℝ)
    (x y : Vec d L) : 0 < coeff H s j x y := by
  unfold coeff
  exact Real.exp_pos _

private theorem weight_cons_eq {d : Dim} {L : Side} {j : ℕ} (H : Cube d L → ℝ) (s : ℝ)
    (x y : Vec d L) (w : Hist d L j)
    (hE : ∀ σ : Cube d L, Real.exp (logD H s (j+1) x (Fin.cons y w) σ) =
      coeff H s j x y * Real.exp (logD H s j (advance s x y) w σ)) :
    weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w) =
      coeff H s j x y * weight H s j (advance s x y) (fun _ _ => (1 : ℝ)) w := by
  simp only [weight, mul_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hE σ]

public theorem auxPathMassStep : Parisi.auxPathMassStepStatement := by
  intro hCons hPos hDens hWM hNorm hStep d L hA H s j hj hFlat x
  have hcons := hCons d L j

  have hprob : IsProbabilityMeasure (baseLaw d L j) := by
    unfold baseLaw
    infer_instance

  have hfl : ∀ x' : Vec d L,
      Integrable (weight H s j x' (fun _ _ => (1 : ℝ))) (baseLaw d L j) ∧
      ∫ w, weight H s j x' (fun _ _ => (1 : ℝ)) w ∂(baseLaw d L j) = 1 :=
    fun x' => (hFlat x').1

  have hfm : Measurable (fun w : Hist d L (j+1) => weight H s (j+1) x (fun _ _ => (1 : ℝ)) w) := by
    have hF : Measurable (fun q : Unit × Hist d L (j+1) × Cube d L =>
        (fun (_ : Unit) => fun (_ : Hist d L (j+1)) (_ : Cube d L) => (1 : ℝ)) q.1 q.2.1 q.2.2) :=
      measurable_const
    have hW := hWM d L hA s (j+1) (Nat.succ_le_of_lt hj) Unit (fun _ => H) (fun _ => x)
      (fun _ => fun _ _ => (1 : ℝ)) measurable_const measurable_const hF
    have hψ : Measurable (fun w : Hist d L (j+1) => ((), w) : Hist d L (j+1) → Unit × Hist d L (j+1)) :=
      measurable_const.prodMk measurable_id
    have hcomp := measurable_comp_aux hW hψ
    exact hcomp

  obtain ⟨_, _, _, hnorm, hback⟩ := hStep hNorm d L hA H s j hj x
  have hN : 0 < mass (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) ∧
      Integrable (fun y => Real.exp (m d (j+1) * (nextLog H s j x y -
        logMean (iid (Torus d L)) (m d (j+1)) (nextLog H s j x))))
        (iid (Torus d L)).toMeasure ∧
      tilt (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) (fun _ => (1 : ℝ)) = 1 ∧
      ∀ g : Vec d L → ℝ, tilt (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) g =
        numerator (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) g /
          mass (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) := hnorm

  have hcoeffEq : ∀ y : Vec d L, coeff H s j x y = Real.exp (m d (j+1) * (nextLog H s j x y -
      logMean (iid (Torus d L)) (m d (j+1)) (nextLog H s j x))) := by
    intro y
    unfold coeff
    rw [hback]
  have hcI : Integrable (fun y => coeff H s j x y) (iid (Torus d L)).toMeasure :=
    hN.2.1.congr (ae_of_all _ fun y => (hcoeffEq y).symm)
  have hcoeffInt1 : ∫ y, coeff H s j x y ∂(iid (Torus d L)).toMeasure = 1 := by
    calc ∫ y, coeff H s j x y ∂(iid (Torus d L)).toMeasure
        = ∫ y, Real.exp (m d (j+1) * (nextLog H s j x y -
            logMean (iid (Torus d L)) (m d (j+1)) (nextLog H s j x))) * 1
            ∂(iid (Torus d L)).toMeasure :=
          integral_congr_ae (ae_of_all _ fun y => by simp only [hcoeffEq y, mul_one])
      _ = tilt (iid (Torus d L)) (m d (j+1)) (nextLog H s j x) (fun _ => (1 : ℝ)) := rfl
      _ = 1 := hN.2.2.1

  have hfibInt : ∀ y : Vec d L,
      Integrable (fun w => weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w))
        (baseLaw d L j) := by
    intro y
    have h1 : (fun w => weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w)) =
        fun w => coeff H s j x y * weight H s j (advance s x y) (fun _ _ => (1 : ℝ)) w :=
      funext fun w => weight_cons_eq H s x y w (fun σ => hDens hPos d L H s j x y w σ)
    rw [h1]
    exact (hfl (advance s x y)).1.const_mul _
  have hinner : ∀ y : Vec d L,
      ∫ w, weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w) ∂(baseLaw d L j) =
        coeff H s j x y := by
    intro y
    have h1 : (fun w => weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w)) =
        fun w => coeff H s j x y * weight H s j (advance s x y) (fun _ _ => (1 : ℝ)) w :=
      funext fun w => weight_cons_eq H s x y w (fun σ => hDens hPos d L H s j x y w σ)
    rw [h1, integral_const_mul, (hfl (advance s x y)).2, mul_one]
  have hfibNorm : ∀ y : Vec d L,
      ∫ w, ‖weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w)‖ ∂(baseLaw d L j) =
        coeff H s j x y := by
    intro y
    have h1 : ∀ w : Hist d L j,
        ‖weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w)‖ =
          coeff H s j x y * weight H s j (advance s x y) (fun _ _ => (1 : ℝ)) w := by
      intro w
      rw [weight_cons_eq H s x y w (fun σ => hDens hPos d L H s j x y w σ)]
      exact Real.norm_of_nonneg
        (mul_nonneg (coeff_pos_aux H s x y).le (weight_one_nonneg H s (advance s x y) w))
    have h2 : (fun w => ‖weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w)‖) =
        fun w => coeff H s j x y * weight H s j (advance s x y) (fun _ _ => (1 : ℝ)) w :=
      funext h1
    rw [h2, integral_const_mul, (hfl (advance s x y)).2, mul_one]

  have hmeasP : AEStronglyMeasurable
      (fun p : Vec d L × Hist d L j => weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons p.1 p.2))
      ((iid (Torus d L)).toMeasure.prod (baseLaw d L j)) :=
    (measurable_comp_aux hfm hcons.measurable).aestronglyMeasurable
  have hIntν : Integrable
      (fun p : Vec d L × Hist d L j => weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons p.1 p.2))
      ((iid (Torus d L)).toMeasure.prod (baseLaw d L j)) :=
    (integrable_prod_iff hmeasP).2
      ⟨ae_of_all _ fun y => hfibInt y, hcI.congr (ae_of_all _ fun y => (hfibNorm y).symm)⟩

  show Integrable (weight H s (j+1) x (fun _ _ => (1 : ℝ))) (baseLaw d L (j+1)) ∧
    ∫ w, weight H s (j+1) x (fun _ _ => (1 : ℝ)) w ∂(baseLaw d L (j+1)) = 1
  have hIntμ : Integrable (weight H s (j+1) x (fun _ _ => (1 : ℝ))) (baseLaw d L (j+1)) := by
    rw [← hcons.map_eq]
    exact integrable_map_aux hcons.measurable hfm.aestronglyMeasurable hIntν
  refine ⟨hIntμ, ?_⟩
  calc ∫ w, weight H s (j+1) x (fun _ _ => (1 : ℝ)) w ∂(baseLaw d L (j+1))
      = ∫ p : Vec d L × Hist d L j,
          weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons p.1 p.2)
          ∂((iid (Torus d L)).toMeasure.prod (baseLaw d L j)) := by
        rw [← hcons.map_eq]
        exact integral_map hcons.measurable.aemeasurable hfm.aestronglyMeasurable
    _ = ∫ y, ∫ w, weight H s (j+1) x (fun _ _ => (1 : ℝ)) (Fin.cons y w) ∂(baseLaw d L j)
          ∂(iid (Torus d L)).toMeasure := integral_prod _ hIntν
    _ = ∫ y, coeff H s j x y ∂(iid (Torus d L)).toMeasure :=
        integral_congr_ae (ae_of_all _ fun y => hinner y)
    _ = 1 := hcoeffInt1

end Parisi.AuxPath.Proofs
