module
public import Parisi.GuerraFinite.Statements.Bonds

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private lemma coord_integrable (I : Type) (i : I) :
    Integrable (fun z : I → ℝ => z i) (iid I).toMeasure := by
  have hg : MemLp (id : ℝ → ℝ) 1 (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal' 1 ENNReal.one_ne_top
  have hgi : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1) :=
    hg.integrable le_rfl
  have hev : Measurable (fun z : I → ℝ => z i) := measurable_pi_apply i
  have hmap : (Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1).map
      (fun z : I → ℝ => z i) = ProbabilityTheory.gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (μ := fun _ : I => ProbabilityTheory.gaussianReal 0 1) i
  have h2 : Integrable (id : ℝ → ℝ)
      ((Measure.infinitePi fun _ : I => ProbabilityTheory.gaussianReal 0 1).map
        (fun z : I → ℝ => z i)) := by
    rw [hmap]
    exact hgi
  have h3 := (integrable_map_measure measurable_id.aestronglyMeasurable
    hev.aemeasurable).mp h2
  exact h3

private lemma integrable_energy (V : Type) [Fintype V] [DecidableEq V]
    (p : Parameters) (h : V → ℝ) (σ : Spin V) :
    Integrable (fun z : Edge V → ℝ =>
      (∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e) + gfField h σ)
      (iid (Edge V)).toMeasure := by
  have hsum : Integrable (fun z : Edge V → ℝ =>
      ∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e)
      (iid (Edge V)).toMeasure :=
    integrable_finsetSum Finset.univ (fun e _ =>
      ((coord_integrable (Edge V) e).const_mul (Real.sqrt (p.t / Fintype.card V))).mul_const
        (edgeSign σ e))
  exact hsum.add (integrable_const _)

public theorem GFOldInt : Parisi.GFOldIntStatement := by
  intro hLS V _ _ p h
  have : Nonempty (Spin V) := ⟨fun _ => true⟩
  exact hLS (Edge V → ℝ) (Spin V) (iid (Edge V)).toMeasure
    (fun z σ => (∑ e : Edge V, Real.sqrt (p.t / Fintype.card V) * z e * edgeSign σ e)
      + gfField h σ)
    (fun σ => integrable_energy V p h σ)

end Parisi.GuerraFinite.Proofs
