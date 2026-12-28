module
public import Parisi.Permutations.Statements.Relabel

namespace Parisi.Permutations.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq (I : Type) :
    (iid I).toMeasure = Measure.infinitePi fun _ : I => gaussianReal 0 1 := rfl

private lemma integrable_id_gaussian :
    Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  memLp_one_iff_integrable.mp
    (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp))

private lemma integrable_abs_coord (I : Type) (i : I) :
    Integrable (fun z : I → ℝ => |z i|)
      (Measure.infinitePi fun _ : I => gaussianReal 0 1) := by
  have hmap : Integrable (fun x : ℝ => |x|)
      ((Measure.infinitePi fun _ : I => gaussianReal 0 1).map (fun z : I → ℝ => z i)) := by
    rw [Measure.infinitePi_map_eval]
    exact integrable_id_gaussian.abs
  exact hmap.comp_measurable (measurable_pi_apply i)

private lemma integrable_linear_envelope_prod (I : Type) [Fintype I] (c : ℝ) (a : I → ℝ) :
    Integrable (fun z : I → ℝ => c + ∑ i, |a i| * |z i|)
      (Measure.infinitePi fun _ : I => gaussianReal 0 1) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset I),
      Integrable (fun z : I → ℝ => |a i| * |z i|)
        (Measure.infinitePi fun _ : I => gaussianReal 0 1) := fun i _ =>
    (integrable_abs_coord I i).const_mul (|a i|)
  have hsum : Integrable (fun z : I → ℝ => ∑ i, |a i| * |z i|)
      (Measure.infinitePi fun _ : I => gaussianReal 0 1) :=
    integrable_finsetSum Finset.univ hterm
  exact (integrable_const c).add hsum

public theorem PermLinearEnvelope : Parisi.PermLinearEnvelopeStatement := by
  intro I _ c a
  rw [Parisi.Permutations.Proofs.iid_toMeasure_eq]
  exact integrable_linear_envelope_prod I c a

end Parisi.Permutations.Proofs
