module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi Parisi.Spatial Parisi.AuxPath

private lemma abs_sum_mul_le_sum_mul_one {α : Type*} [Fintype α]
    (e G : α → ℝ) (b : ℝ) (he : ∀ a, 0 ≤ e a) (hG : ∀ a, |G a| ≤ b) :
    |∑ a, e a * G a| ≤ b * ∑ a, e a * 1 := by
  calc |∑ a, e a * G a| ≤ ∑ a, |e a * G a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, e a * |G a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (he a)]
    _ ≤ ∑ a, e a * b :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hG a) (he a)
    _ = b * ∑ a, e a * 1 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring

private lemma weight_measurable_const (hMeas : Parisi.auxPathWeightMeasStatement)
    (d : Dim) (L : Side) (han : Parisi.AuxPath.analytic d L)
    (H : Cube d L → ℝ) (s : ℝ) (j : ℕ) (hj : j ≤ depth d)
    (x : Vec d L) (F : Pay d L j) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun w : Hist d L j => Parisi.AuxPath.weight H s j x F w) := by
  have hC : Measurable (fun _ : Unit => H) := measurable_const
  have hX : Measurable (fun _ : Unit => x) := measurable_const
  have hFq : Measurable (fun q : Unit × Hist d L j × Cube d L =>
      (fun _ : Unit => F) q.1 q.2.1 q.2.2) := hF.comp measurable_snd
  have h := hMeas d L han s j hj Unit (fun _ => H) (fun _ => x) (fun _ => F) hC hX hFq
  have hpair : Measurable (fun w : Hist d L j => ((), w) : Hist d L j → Unit × Hist d L j) :=
    measurable_const.prodMk measurable_id
  have h3 := h.comp hpair
  exact h3

public theorem auxPathWeightInt : Parisi.auxPathWeightIntStatement := by
  intro hMeas d L han H s j hj x hflat F b hallow
  obtain ⟨hI1, hint1⟩ := hflat
  have hF : Measurable (Function.uncurry F) := hallow.2.1
  have hb : ∀ w σ, |F w σ| ≤ b := hallow.2.2
  have hmeasW := weight_measurable_const hMeas d L han H s j hj x F hF
  have hbound : ∀ w, |Parisi.AuxPath.weight H s j x F w|
      ≤ b * Parisi.AuxPath.weight H s j x (fun _ _ => 1) w := fun w =>
    abs_sum_mul_le_sum_mul_one (fun σ => Real.exp (Parisi.AuxPath.logD H s j x w σ))
      (fun σ => F w σ) b (fun σ => (Real.exp_pos _).le) (fun σ => hb w σ)
  have hint : Integrable (fun w => Parisi.AuxPath.weight H s j x F w)
      (Parisi.AuxPath.baseLaw d L j) := by
    refine Integrable.mono' (hI1.const_mul b) hmeasW.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact hbound w
  refine ⟨hint, ?_⟩
  have h1 : ∫ w, |Parisi.AuxPath.weight H s j x F w| ∂(Parisi.AuxPath.baseLaw d L j)
      ≤ ∫ w, b * Parisi.AuxPath.weight H s j x (fun _ _ => 1) w
        ∂(Parisi.AuxPath.baseLaw d L j) :=
    integral_mono hint.abs (hI1.const_mul b) (fun w => hbound w)
  calc _ ≤ ∫ w, b * Parisi.AuxPath.weight H s j x (fun _ _ => 1) w
        ∂(Parisi.AuxPath.baseLaw d L j) := h1
    _ = b := by rw [integral_const_mul, hint1, mul_one]

end Parisi.AuxPath.Proofs
