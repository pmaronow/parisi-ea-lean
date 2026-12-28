module
public import Parisi.AuxPath.Statements.Tower

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Spatial

private lemma weight_const {d : Dim} {L : Side} {j : ℕ} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (c : ℝ) (w : Hist d L j) :
    weight H s j x (fun _ _ => c) w = c * weight H s j x (fun _ _ => 1) w := by
  unfold weight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

private lemma weight_lin {d : Dim} {L : Side} {j : ℕ} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (F G : Pay d L j) (a : ℝ) (w : Hist d L j) :
    weight H s j x (fun w σ => F w σ + a * G w σ) w =
      weight H s j x F w + a * weight H s j x G w := by
  unfold weight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  ring

private lemma allowed_lin {d : Dim} {L : Side} {j : ℕ} {F G : Pay d L j} {a b c : ℝ}
    (hF : allowed F b) (hG : allowed G c) :
    allowed (fun w σ => F w σ + a * G w σ) (b + |a| * c) := by
  obtain ⟨hb, hFm, hFb⟩ := hF
  obtain ⟨hc, hGm, hGc⟩ := hG
  refine ⟨add_nonneg hb (mul_nonneg (abs_nonneg a) hc), ?_, ?_⟩
  · exact hFm.add (hGm.const_mul a)
  · intro w σ
    calc |F w σ + a * G w σ| ≤ |F w σ| + |a * G w σ| := abs_add_le _ _
      _ = |F w σ| + |a| * |G w σ| := by rw [abs_mul]
      _ ≤ b + |a| * c :=
        add_le_add (hFb w σ) (mul_le_mul_of_nonneg_left (hGc w σ) (abs_nonneg a))

private lemma allowed_const {d : Dim} {L : Side} {j : ℕ} (t : ℝ) :
    allowed (fun (_ : Hist d L j) (_ : Cube d L) => t) |t| := by
  refine ⟨abs_nonneg t, ?_, ?_⟩
  · exact measurable_const
  · intro w σ
    exact le_refl _

public theorem auxPathLinear : Parisi.auxPathLinearStatement := by
  intro hFlat hInt hMeas d L hana H
  unfold rootLinear
  have hfl : flatAt H 1 (depth d) := hFlat d L hana H 1 (depth d) le_rfl
  have hmass : flatMass H 1 (depth d) 0 := (hfl 0).1
  have hone : ∫ w, weight H 1 (depth d) 0 (fun _ _ => 1) w ∂baseLaw d L (depth d) = 1 :=
    hmass.2
  have hint0 : ∀ (F : Pay d L (depth d)) (b : ℝ), allowed F b →
      Integrable (weight H 1 (depth d) 0 F) (baseLaw d L (depth d)) ∧
      ∫ w, weight H 1 (depth d) 0 F w ∂baseLaw d L (depth d) = initial H F :=
    fun F b hF => (hfl 0).2 F b hF
  refine ⟨fun t => ?_, fun F G a b c hF hG => ?_, fun F b hF hnn => ?_⟩
  · obtain ⟨_, he⟩ := hint0 _ _ (allowed_const (d := d) (L := L) (j := depth d) t)
    have key : ∫ w, weight H 1 (depth d) 0 (fun _ _ => t) w ∂baseLaw d L (depth d) =
        ∫ w, t * weight H 1 (depth d) 0 (fun _ _ => 1) w ∂baseLaw d L (depth d) := by
      congr 1
      funext w
      exact weight_const H 1 0 t w
    rw [← he, key, integral_const_mul, hone, mul_one]
  · have hFG := allowed_lin (a := a) hF hG
    obtain ⟨iF, eF⟩ := hint0 F b hF
    obtain ⟨iG, eG⟩ := hint0 G c hG
    obtain ⟨_, eFG⟩ := hint0 _ _ hFG
    rw [← eFG, ← eF, ← eG]
    simp only [weight_lin]
    rw [integral_add iF (iG.const_mul a), integral_const_mul]
  · obtain ⟨iF, eF⟩ := hint0 F b hF
    have hw : ∀ w, 0 ≤ weight H 1 (depth d) 0 F w := fun w =>
      Finset.sum_nonneg fun σ _ => mul_nonneg (Real.exp_pos _).le (hnn w σ)
    rw [← eF]
    refine ⟨integral_nonneg hw, ?_⟩
    have hI := (hInt hMeas d L hana H 1 (depth d) le_rfl 0 hmass F b hF).2
    calc ∫ w, weight H 1 (depth d) 0 F w ∂baseLaw d L (depth d)
        ≤ |∫ w, weight H 1 (depth d) 0 F w ∂baseLaw d L (depth d)| := le_abs_self _
      _ ≤ ∫ w, |weight H 1 (depth d) 0 F w| ∂baseLaw d L (depth d) := by
          have := norm_integral_le_integral_norm (μ := baseLaw d L (depth d))
            (weight H 1 (depth d) 0 F)
          simpa [Real.norm_eq_abs] using this
      _ ≤ b := hI

end Parisi.AuxPath.Proofs
