module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.Cascade

private lemma leafField_eq_sum {d : Dim} {L : Side} (w : Law (Leaves d))
    (z : Marks (depth d) (Vec d L)) (α : Leaves d) (x : Torus d L) :
    leafField (w, z) α x = Real.sqrt (delta d) * ∑ i : Fin (depth d), pathMarks α z i x := by
  simp [leafField, pathAt, pathMarks]

private lemma sqrt_mul_sqrt_mul (c : ℝ) (hc : 0 ≤ c) (A B : ℝ) :
    (Real.sqrt c * A) * (Real.sqrt c * B) = c * (A * B) := by
  have h := Real.mul_self_sqrt hc
  calc (Real.sqrt c * A) * (Real.sqrt c * B) = (Real.sqrt c * Real.sqrt c) * (A * B) := by ring
    _ = c * (A * B) := by rw [h]

private lemma sum_indicator_eq {d : Dim} {L : Side} (α β : Leaves d) (x y : Torus d L) :
    (∑ i : Fin (depth d), ∑ j : Fin (depth d),
        (if i = j ∧ child α i = child β i ∧ x = y then (1 : ℝ) else 0)) =
      if x = y then (akShared (d := d) α β : ℝ) else 0 := by
  by_cases hxy : x = y
  · simp [hxy, akShared, ite_and, Finset.sum_boole]
  · simp [hxy]

public theorem AKSumCov : Parisi.AKSumCovStatement := by
  unfold Parisi.AKSumCovStatement
  intro d L hδ w α β x y h f
  have hij : ∀ i j : Fin (depth d),
      Integrable (fun z : AKMarks d L => pathMarks α z i x * pathMarks β z j y)
        (akMarksLaw d L).toMeasure ∧
      (∫ z, pathMarks α z i x * pathMarks β z j y ∂(akMarksLaw d L).toMeasure) =
        if i = j ∧ child α i = child β i ∧ x = y then (1 : ℝ) else 0 :=
    fun i j => h i j
  have hpt : ∀ z : AKMarks d L, f z = delta d *
      ∑ i : Fin (depth d), ∑ j : Fin (depth d), pathMarks α z i x * pathMarks β z j y := by
    intro z
    show leafField (w, z) α x * leafField (w, z) β y = _
    rw [leafField_eq_sum, leafField_eq_sum, sqrt_mul_sqrt_mul _ hδ.le, Fintype.sum_mul_sum]
  have hsum : Integrable (fun z : AKMarks d L =>
      ∑ i : Fin (depth d), ∑ j : Fin (depth d), pathMarks α z i x * pathMarks β z j y)
      (akMarksLaw d L).toMeasure :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hij i j).1))
  have e : f = fun z : AKMarks d L => delta d *
      ∑ i : Fin (depth d), ∑ j : Fin (depth d), pathMarks α z i x * pathMarks β z j y :=
    funext hpt
  refine ⟨?_, ?_⟩
  · rw [e]
    exact hsum.const_mul _
  · have hval : ∀ i j : Fin (depth d),
        (∫ z, pathMarks α z i x * pathMarks β z j y ∂(akMarksLaw d L).toMeasure) =
          if i = j ∧ child α i = child β i ∧ x = y then (1 : ℝ) else 0 :=
      fun i j => (hij i j).2
    rw [e, integral_const_mul,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hij i j).1)),
      Finset.sum_congr rfl (fun i _ =>
        integral_finsetSum _ (fun j _ => (hij i j).1))]
    simp only [hval]
    rw [sum_indicator_eq]
    by_cases hxy : x = y <;> simp [hxy]

end Parisi.AuxKernel.Proofs
