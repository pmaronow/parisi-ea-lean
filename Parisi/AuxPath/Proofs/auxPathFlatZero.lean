module
public import Parisi.AuxPath.Statements.Density

namespace Parisi.AuxPath.Proofs

open MeasureTheory Parisi Parisi.AuxPath Parisi.Spatial

private theorem levels_ne_zero' (d : Dim) : ((levels d : ℕ) : ℝ) ≠ 0 := by
  unfold levels
  positivity

private theorem m_zero' (d : Dim) : m d 0 = 1 := by
  unfold m
  rw [Nat.cast_zero, sub_zero, div_self (levels_ne_zero' d)]

private theorem posAt_zero' {d : Dim} {L : Side} (s : ℝ) (x : Vec d L)
    (w : Hist d L 0) : posAt s x w 0 = x := by
  funext a
  simp [posAt]

private theorem backward_zero' {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) : Parisi.Spatial.backward H s 0 x = Real.log (partition (endEnergy H x)) :=
  rfl

private theorem partition_endEnergy_pos' {d : Dim} {L : Side} (H : Cube d L → ℝ)
    (x : Vec d L) : 0 < partition (endEnergy H x) := by
  unfold partition
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

private theorem logD_zero' {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (w : Hist d L 0) (σ : Cube d L) :
    logD H s 0 x w σ = endEnergy H x σ - Real.log (partition (endEnergy H x)) := by
  simp only [logD, posAt_zero', m_zero', backward_zero', Finset.range_zero,
    Finset.sum_empty, zero_div, sub_zero, one_mul]

private theorem weight_zero_eq' {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (F : Pay d L 0) (w : Hist d L 0) :
    weight H s 0 x F w = walk H s 0 x F := by
  have hw : w = (Fin.elim0 : Hist d L 0) := Subsingleton.elim _ _
  subst hw
  show (∑ σ, Real.exp (logD H s 0 x Fin.elim0 σ) * F Fin.elim0 σ) =
    (∑ σ, Real.exp (endEnergy H x σ) * F Fin.elim0 σ) / partition (endEnergy H x)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [logD_zero', Real.exp_sub, Real.exp_log (partition_endEnergy_pos' H x)]
  ring

private theorem baseLaw_zero_isFinite' (d : Dim) (L : Side) :
    IsFiniteMeasure (baseLaw d L 0) := by
  unfold baseLaw
  rw [Measure.pi_of_empty]
  infer_instance

private theorem baseLaw_zero_univ' (d : Dim) (L : Side) :
    baseLaw d L 0 Set.univ = 1 := by
  unfold baseLaw
  rw [Measure.pi_of_empty]
  simp

private theorem walk_zero_one' {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) : walk H s 0 x (fun _ _ => (1 : ℝ)) = 1 := by
  show (∑ σ, Real.exp (endEnergy H x σ) * 1) / partition (endEnergy H x) = 1
  simp only [mul_one]
  exact div_self (partition_endEnergy_pos' H x).ne'

private theorem integral_zero_const' {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) (F : Pay d L 0) :
    Integrable (weight H s 0 x F) (baseLaw d L 0) ∧
      (∫ w, weight H s 0 x F w ∂baseLaw d L 0) = walk H s 0 x F := by
  have := baseLaw_zero_isFinite' d L
  have hfun : weight H s 0 x F = fun _ => walk H s 0 x F :=
    funext fun w => weight_zero_eq' H s x F w
  have hreal : (baseLaw d L 0).real Set.univ = 1 := by
    rw [measureReal_def, baseLaw_zero_univ' d L, ENNReal.toReal_one]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact integrable_const _
  · rw [hfun, integral_const, hreal, one_smul]

private theorem flatMass_zero' {d : Dim} {L : Side} (H : Cube d L → ℝ) (s : ℝ)
    (x : Vec d L) : flatMass H s 0 x := by
  unfold flatMass
  exact ⟨(integral_zero_const' H s x (fun _ _ => (1 : ℝ))).1,
    (integral_zero_const' H s x (fun _ _ => (1 : ℝ))).2.trans (walk_zero_one' H s x)⟩

public theorem auxPathFlatZero : Parisi.auxPathFlatZeroStatement := by
  unfold Parisi.auxPathFlatZeroStatement Parisi.AuxPath.flatAt
  intro d L H s x
  exact ⟨flatMass_zero' H s x, fun F _ _ => integral_zero_const' H s x F⟩

end Parisi.AuxPath.Proofs
