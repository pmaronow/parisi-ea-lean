module

public import Parisi.PeriodicApproximation.Statements.Cylinders
import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
open MeasureTheory Filter
namespace Parisi

theorem paSampleBound_of_law (hs : PaSampleLawStatement)
    (hc : PaCylinderContinuousStatement) : PaSampleBoundStatement := by
  intro hw d n W F hW C hF
  obtain ⟨hcont, hm, _, hi⟩ := hc hw d n W F hW
  have hb (Q : Ensemble (Lattice d)) : ‖∫ G, paPiEval F G ∂Q.toMeasure‖ ≤ C := by
    obtain ⟨R, hR⟩ := hs d n Q
    rw [(hR F hm (hi Q)).2]
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := R.toMeasure) (f := F) (Eventually.of_forall hF))
  refine ⟨hcont, hb, fun G => ?_⟩
  have h := hb (diracProba G)
  change ‖∫ x, paPiEval F x ∂Measure.dirac G‖ ≤ C at h
  rwa [integral_dirac' _ _ hm.stronglyMeasurable] at h

theorem paSinglePi : PaSinglePiStatement := by
  intro d g G
  refine ⟨g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  have he := measurePreserving_eval (fun _ : Fin 1 => G.toMeasure) 0
  have h := integral_map (μ := Measure.pi (fun _ : Fin 1 => G.toMeasure))
    he.measurable.aemeasurable g.continuous.aestronglyMeasurable
  rw [he.map_eq] at h
  exact h.symm

theorem paSingleMoment_of_sample (hb : PaSampleBoundStatement)
    (he : PaSinglePiStatement) : PaSingleMomentStatement := by
  intro hw d W g hW hg
  let F : C(Fin 1 → Spin (Lattice d), ℝ) :=
    ⟨fun σ => g (σ 0), g.continuous.comp (continuous_apply 0)⟩
  have h := hb hw d 1 W F (fun σ τ hστ => hW (σ 0) (τ 0) (hστ 0)) 1
    (fun σ => hg (σ 0))
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ h.1 1 h.2.2,
    fun G => (he d g G).2⟩

theorem paSingleMoment_of_leaves (hs : PaSampleLawStatement)
    (hc : PaCylinderContinuousStatement) : PaSingleMomentStatement :=
  paSingleMoment_of_sample (paSampleBound_of_law hs hc) paSinglePi

end Parisi
