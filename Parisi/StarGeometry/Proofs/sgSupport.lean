module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory

private lemma sg_pinEvent_measurableSet {V : Type} (B : Finset V) :
    MeasurableSet (Parisi.pinEvent B) := by
  have h : Parisi.pinEvent B =
      ⋂ x ∈ (B : Set V), (fun σ : V → Bool => σ x) ⁻¹' {true} := by
    ext σ
    simp [Parisi.pinEvent]
  rw [h]
  exact MeasurableSet.biInter (Finset.countable_toSet B)
    fun x _ => measurable_pi_apply x (measurableSet_singleton true)

private lemma sg_coord_pinned {V : Type} (G : Parisi.Law (V → Bool)) (B : Finset V)
    (hG : G.toMeasure (Parisi.pinEvent B) = 1) (k : ℕ) :
    ∀ᵐ σ ∂(Measure.infinitePi fun _ : ℕ => G.toMeasure), σ k ∈ Parisi.pinEvent B := by
  have hE : MeasurableSet (Parisi.pinEvent B) := sg_pinEvent_measurableSet B
  have hk : MeasurableSet ((fun σ : ℕ → V → Bool => σ k) ⁻¹' Parisi.pinEvent B) :=
    measurable_pi_apply k hE
  have hmap : (Measure.infinitePi fun _ : ℕ => G.toMeasure).map (fun σ => σ k) = G.toMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ => G.toMeasure) k
  apply (mem_ae_iff_prob_eq_one hk).2
  calc (Measure.infinitePi fun _ : ℕ => G.toMeasure) ((fun σ : ℕ → V → Bool => σ k) ⁻¹' Parisi.pinEvent B)
      = ((Measure.infinitePi fun _ : ℕ => G.toMeasure).map (fun σ => σ k)) (Parisi.pinEvent B) :=
        (Measure.map_apply (measurable_pi_apply k) hE).symm
    _ = G.toMeasure (Parisi.pinEvent B) := by rw [hmap]
    _ = 1 := hG

public theorem sgSupport : Parisi.sgSupportStatement := by
  intro d L B G hG
  change ∀ᵐ σ ∂(Measure.infinitePi fun _ : ℕ => G.toMeasure), Parisi.sgPinned B σ
  filter_upwards [sg_coord_pinned G B hG 0, sg_coord_pinned G B hG 1] with σ h0 h1
  exact ⟨h0, h1⟩

end Parisi.StarGeometry.Proofs
