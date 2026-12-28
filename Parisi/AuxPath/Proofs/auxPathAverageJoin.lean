module
public import Parisi.AuxPath.Statements.Density

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.AuxPath.Proofs
open Parisi Parisi.Spatial Parisi.AuxPath

private instance instSFiniteBaseLaw {d : Dim} {L : Side} {j : ℕ} :
    SFinite (baseLaw d L j) := by
  unfold baseLaw
  infer_instance

private theorem pathMean_eq_joint {d : Dim} {L : Side}
    (hS : Parisi.auxPathSplitStatement) (hR : Parisi.auxPathDensityRootStatement)
    (p : Parameters) (s : ℝ) (F : Noise (Torus d L) → Pay d L (depth d))
    (hI : Integrable (fun q : Noise (Torus d L) × Hist d L (depth d) =>
      weight (profileEnergy p (torusK d L) q.1) s (depth d) 0 (F q.1) q.2)
      ((iid (Features (Torus d L))).toMeasure.prod (baseLaw d L (depth d)))) :
    pathMean p s (fun z => F (noisePart z) (pathPart z)) =
      ∫ q, weight (profileEnergy p (torusK d L) q.1) s (depth d) 0 (F q.1) q.2
        ∂((iid (Features (Torus d L))).toMeasure.prod (baseLaw d L (depth d))) := by
  have hmp := hS d L
  have hpt : ∀ z : Inputs d L → ℝ,
      (∑ σ, Real.exp (pathLog p s z σ) * F (noisePart z) (pathPart z) σ) =
        weight (profileEnergy p (torusK d L) (noisePart z)) s (depth d) 0
          (F (noisePart z)) (pathPart z) := by
    intro z
    unfold weight
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hR p d L s z σ]
  have hae : AEStronglyMeasurable
      (fun q : Noise (Torus d L) × Hist d L (depth d) =>
        weight (profileEnergy p (torusK d L) q.1) s (depth d) 0 (F q.1) q.2)
      (Measure.map (fun z : Inputs d L → ℝ => (noisePart z, pathPart z))
        (iid (Inputs d L)).toMeasure) := by
    rw [hmp.map_eq]
    exact hI.aestronglyMeasurable
  have key := integral_map hmp.measurable.aemeasurable hae
  rw [hmp.map_eq] at key
  simp only [pathMean, hpt]
  exact key.symm

private theorem pathMean_eq_inner {d : Dim} {L : Side}
    (hS : Parisi.auxPathSplitStatement) (hR : Parisi.auxPathDensityRootStatement)
    (p : Parameters) (s : ℝ) (F : Noise (Torus d L) → Pay d L (depth d))
    (hI : Integrable (fun q : Noise (Torus d L) × Hist d L (depth d) =>
      weight (profileEnergy p (torusK d L) q.1) s (depth d) 0 (F q.1) q.2)
      ((iid (Features (Torus d L))).toMeasure.prod (baseLaw d L (depth d)))) :
    pathMean p s (fun z => F (noisePart z) (pathPart z)) =
      ∫ ω, (∫ w, weight (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω) w
        ∂(baseLaw d L (depth d))) ∂((iid (Features (Torus d L))).toMeasure) :=
  (pathMean_eq_joint hS hR p s F hI).trans (integral_prod _ hI)

public theorem auxPathAverageJoin : Parisi.auxPathAverageJoinStatement := by
  unfold Parisi.auxPathAverageJoinStatement Parisi.auxPathAverageStatement
  intro hS hR hF hM hW hA p d L han s

  have hjoint : ∀ (F : Noise (Torus d L) → Pay d L (depth d)) (b : ℝ), testOK F b →
      Integrable (fun q : Noise (Torus d L) × Hist d L (depth d) =>
        weight (profileEnergy p (torusK d L) q.1) s (depth d) 0 (F q.1) q.2)
        ((iid (Features (Torus d L))).toMeasure.prod (baseLaw d L (depth d))) :=
    fun F b hb => hA hF hM hW p d L han s F b hb

  have hsec : ∀ (F : Noise (Torus d L) → Pay d L (depth d)) (b : ℝ), testOK F b → ∀ ω,
      ∫ w, weight (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω) w
        ∂(baseLaw d L (depth d)) =
      walk (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω) := by
    intro F b hb ω
    unfold testOK at hb
    have hm : Measurable (fun r : Hist d L (depth d) × Cube d L => F ω r.1 r.2) := by
      have h := hb.2.1.comp
        (measurable_const.prodMk measurable_id :
          Measurable fun r : Hist d L (depth d) × Cube d L => (ω, r))
      exact h
    have hal : allowed (F ω) b := by
      unfold allowed
      exact ⟨hb.1, hm, fun w σ => hb.2.2 ω w σ⟩
    exact ((hF d L han (profileEnergy p (torusK d L) ω) s (depth d) le_rfl 0).2 (F ω) b hal).2
  refine ⟨?_, ?_⟩
  ·
    have hone : testOK (d := d) (L := L) (fun _ _ _ => (1:ℝ)) 1 := by
      unfold testOK
      exact ⟨zero_le_one, measurable_const, fun _ _ _ => by norm_num⟩
    have hI1 : Integrable (fun q : Noise (Torus d L) × Hist d L (depth d) =>
        weight (profileEnergy p (torusK d L) q.1) s (depth d) 0
          ((fun _ _ _ => (1:ℝ)) q.1) q.2)
        ((iid (Features (Torus d L))).toMeasure.prod (baseLaw d L (depth d))) :=
      hjoint (fun _ _ _ => (1:ℝ)) 1 hone
    have hN : pathMean p s (fun _ _ => (1:ℝ)) =
        ∫ ω, (∫ w, weight (profileEnergy p (torusK d L) ω) s (depth d) 0
            ((fun _ _ _ => (1:ℝ)) ω) w ∂(baseLaw d L (depth d)))
            ∂((iid (Features (Torus d L))).toMeasure) :=
      pathMean_eq_inner hS hR p s (fun _ _ _ => (1:ℝ)) hI1
    rw [hN]
    have hU : ∀ ω, (∫ w, weight (profileEnergy p (torusK d L) ω) s (depth d) 0
        (fun _ _ => (1:ℝ)) w ∂(baseLaw d L (depth d))) = 1 := fun ω =>
      (hF d L han (profileEnergy p (torusK d L) ω) s (depth d) le_rfl 0).1.2
    simp only [hU]
    rw [integral_const, probReal_univ, one_smul]
  ·
    intro F b hb
    have hI := hjoint F b hb
    refine ⟨?_, ?_⟩
    · have hfun : (fun ω => walk (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω)) =
          fun ω => ∫ w, weight (profileEnergy p (torusK d L) ω) s (depth d) 0 (F ω) w
            ∂(baseLaw d L (depth d)) := by
        funext ω
        exact (hsec F b hb ω).symm
      rw [hfun]
      exact hI.integral_prod_left
    · rw [pathMean_eq_inner hS hR p s F hI]
      unfold averaged
      congr 1
      funext ω
      exact hsec F b hb ω

end Parisi.AuxPath.Proofs
