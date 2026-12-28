module
public import Parisi.Regression.Statements.Sampling

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Parisi.Regression.Proofs

private theorem measurable_regEnv_aux {I : Type} (f : (I ⊕ I → ℝ) → (I → ℝ) × (I → ℝ))
    (hf : Measurable f) : Measurable (Parisi.regEnv f) := by
  have hsum : Measurable (fun x : Parisi.RegInput I =>
      (Sum.elim (fun j => x.1 (Sum.inl j)) x.2 : I ⊕ I → ℝ)) := by
    refine Measurable.of_eval fun i => ?_
    rcases i with j | j
    · exact (measurable_pi_apply (Sum.inl j)).comp measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hA : Measurable (fun x : Parisi.RegInput I => fun e => x.1 (Sum.inr e)) :=
    Measurable.of_eval fun e => (measurable_pi_apply (Sum.inr e)).comp measurable_fst
  exact Measurable.prodMk hA (hf.comp hsum)

private theorem regOriginalImage_core : Parisi.RegOriginalImageStatement := by
  intro p C s hsamp hold hshift hphys htilt
  obtain ⟨-, -, -, -, hform, -⟩ := hsamp
  have hE : Measurable (Parisi.regEnv (Parisi.Local.shiftedPair p.γ (Parisi.regV p s))) :=
    measurable_regEnv_aux _ hshift
  refine Measure.ext fun S hS => ?_
  have hT : MeasurableSet (Parisi.regOldMap p s ⁻¹' S) := hold hS

  have hL : (Parisi.regOriginal p s).map (Parisi.regOldMap p s) S
      = ∫⁻ x, (replicas (Parisi.regTilt p s x)).toMeasure
          (Prod.mk (fun j => Real.sqrt (Parisi.regV p s j) * x.2 j) ⁻¹' S)
          ∂(Parisi.regBase s.U) := by
    rw [Measure.map_apply hold hS]
    refine Eq.trans (lintegral_indicator_one hT).symm ?_
    refine (hform _ (measurable_one.indicator hT)).trans ?_
    refine lintegral_congr fun x => ?_
    have hset : MeasurableSet
        (Prod.mk (fun j => Real.sqrt (Parisi.regV p s j) * x.2 j) ⁻¹' S) :=
      measurable_prodMk_left hS
    exact lintegral_indicator_one hset

  have hkS : Measurable (fun y : Parisi.RegEnv s.U =>
      (replicas (Parisi.regPhysical p s y)).toMeasure.map (Prod.mk y.2.2) S) :=
    (Measure.measurable_coe hS).comp hphys
  have hR : Parisi.regMarkLaw ((Parisi.regBase s.U).map
      (Parisi.regEnv (Parisi.Local.shiftedPair p.γ (Parisi.regV p s))))
      (Parisi.regPhysical p s) S
      = ∫⁻ x, (replicas (Parisi.regTilt p s x)).toMeasure
          (Prod.mk (fun j => Real.sqrt (Parisi.regV p s j) * x.2 j) ⁻¹' S)
          ∂(Parisi.regBase s.U) := by
    unfold Parisi.regMarkLaw
    refine Eq.trans (Measure.bind_apply hS hphys.aemeasurable) ?_
    refine Eq.trans (lintegral_map hkS hE) ?_
    refine lintegral_congr fun x => ?_
    have hx : ((replicas (Parisi.regPhysical p s
        (Parisi.regEnv (Parisi.Local.shiftedPair p.γ (Parisi.regV p s)) x))).toMeasure.map
        (Prod.mk (Parisi.regEnv (Parisi.Local.shiftedPair p.γ (Parisi.regV p s)) x).2.2)) S
        = (replicas (Parisi.regTilt p s x)).toMeasure
          (Prod.mk (fun j => Real.sqrt (Parisi.regV p s j) * x.2 j) ⁻¹' S) := by
      rw [← htilt x]
      exact Measure.map_apply (measurable_prodMk_left) hS
    exact hx
  exact (hL.trans hR.symm)

public theorem RegOriginalImage : Parisi.RegOriginalImageStatement :=
  regOriginalImage_core

end Parisi.Regression.Proofs
