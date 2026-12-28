module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory

private theorem tilt_eq_lin {r : ℕ} (c : ℝ) (d y : Fin r → ℝ) :
    Parisi.FiniteRecursion.tilt d c y =
      c * Parisi.Local.lin (fun i => Real.sqrt (d i)) y := rfl

private theorem iid_lin_exp (I : Type) [Fintype I]
    (hG : Parisi.Contracts.GaussianStatement) (a : I → ℝ) (c : ℝ) :
    Integrable (fun z : I → ℝ => Real.exp (c * Parisi.Local.lin a z))
        (Parisi.iid I).toMeasure ∧
      (∫ z : I → ℝ, Real.exp (c * Parisi.Local.lin a z) ∂(Parisi.iid I).toMeasure) =
        Real.exp (c ^ 2 * Parisi.Local.sqNorm a / 2) := by
  have hmap : (Parisi.iid I).toMeasure.map (Parisi.Local.lin a) =
      gaussianReal 0 (Parisi.Local.sqNorm a).toNNReal := hG.2.2.2.1 I a a |>.1
  have hnn : 0 ≤ Parisi.Local.sqNorm a := by
    unfold Parisi.Local.sqNorm
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hm : Measurable (Parisi.Local.lin a) := by
    unfold Parisi.Local.lin
    fun_prop
  have hgm : AEStronglyMeasurable (fun x : ℝ => Real.exp (c * x))
      ((Parisi.iid I).toMeasure.map (Parisi.Local.lin a)) :=
    (by fun_prop : Measurable fun x : ℝ => Real.exp (c * x)).aestronglyMeasurable
  have hint : Integrable (fun x : ℝ => Real.exp (c * x))
      (gaussianReal 0 (Parisi.Local.sqNorm a).toNNReal) :=
    integrable_exp_mul_gaussianReal c
  have hcomp : Integrable (fun z : I → ℝ => Real.exp (c * Parisi.Local.lin a z))
      (Parisi.iid I).toMeasure := by
    have h : Integrable ((fun x : ℝ => Real.exp (c * x)) ∘ Parisi.Local.lin a)
        (Parisi.iid I).toMeasure :=
      (integrable_map_measure (μ := (Parisi.iid I).toMeasure) hgm hm.aemeasurable).mp
        (by rw [hmap]; exact hint)
    exact h
  refine ⟨hcomp, ?_⟩
  have hint_eq : (∫ z : I → ℝ, Real.exp (c * Parisi.Local.lin a z) ∂(Parisi.iid I).toMeasure) =
      ∫ x : ℝ, Real.exp (c * x) ∂((Parisi.iid I).toMeasure.map (Parisi.Local.lin a)) :=
    (integral_map (μ := (Parisi.iid I).toMeasure) hm.aemeasurable hgm).symm
  have hmgf : (∫ x : ℝ, Real.exp (c * x) ∂(gaussianReal 0 (Parisi.Local.sqNorm a).toNNReal)) =
      Real.exp (0 * c + (Parisi.Local.sqNorm a) * c ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (Parisi.Local.sqNorm a).toNNReal)) c
    rw [Real.coe_toNNReal _ hnn] at h
    exact h
  rw [hint_eq, hmap, hmgf]
  congr 1
  ring

private theorem iid_tilt_moment (r : ℕ) (d : Fin r → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hG : Parisi.Contracts.GaussianStatement) :
    Integrable (fun y : Fin r → ℝ => Real.exp (Parisi.FiniteRecursion.tilt d (-2) y))
        (Parisi.iid (Fin r)).toMeasure ∧
      (∫ y : Fin r → ℝ, Real.exp (Parisi.FiniteRecursion.tilt d (-2) y)
          ∂(Parisi.iid (Fin r)).toMeasure) = Real.exp (2 * ∑ i, d i) := by
  have hsq : Parisi.Local.sqNorm (fun i => Real.sqrt (d i)) = ∑ i, d i := by
    unfold Parisi.Local.sqNorm
    exact Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hd i))
  have key := iid_lin_exp (Fin r) hG (fun i => Real.sqrt (d i)) (-2)
  rw [hsq] at key
  have hexp : Real.exp ((-2 : ℝ) ^ 2 * (∑ i, d i) / 2) = Real.exp (2 * ∑ i, d i) := by
    congr 1
    ring
  rw [hexp] at key
  exact key

public theorem PathMoment : Parisi.FiniteRecursion.PathMomentStatement := by
  intro hG hP r d hd α
  obtain ⟨hmeas, hmap⟩ := hP r α
  obtain ⟨hint, hval⟩ := iid_tilt_moment r d hd hG
  have hgm : AEStronglyMeasurable
      (fun y : Fin r → ℝ => Real.exp (Parisi.FiniteRecursion.tilt d (-2) y))
      ((Parisi.Cascade.markLaw (Parisi.FiniteRecursion.normals r)).toMeasure.map
        (Parisi.Cascade.pathMarks α)) := by
    rw [hmap]
    exact hint.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · have h : Integrable
        ((fun y : Fin r → ℝ => Real.exp (Parisi.FiniteRecursion.tilt d (-2) y)) ∘
          Parisi.Cascade.pathMarks α)
        (Parisi.Cascade.markLaw (Parisi.FiniteRecursion.normals r)).toMeasure :=
      (integrable_map_measure hgm hmeas.aemeasurable).mp (by rw [hmap]; exact hint)
    exact h
  · have hint_eq :
        (∫ z, Real.exp (Parisi.FiniteRecursion.tilt d (-2) (Parisi.Cascade.pathMarks α z))
          ∂(Parisi.Cascade.markLaw (Parisi.FiniteRecursion.normals r)).toMeasure) =
        ∫ y, Real.exp (Parisi.FiniteRecursion.tilt d (-2) y)
          ∂((Parisi.Cascade.markLaw (Parisi.FiniteRecursion.normals r)).toMeasure.map
            (Parisi.Cascade.pathMarks α)) :=
      (integral_map hmeas.aemeasurable hgm).symm
    rw [hint_eq, hmap]
    exact hval

end Parisi.FiniteRecursion.Proofs
