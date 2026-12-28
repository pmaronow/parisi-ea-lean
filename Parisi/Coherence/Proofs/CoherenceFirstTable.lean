module
public import Parisi.Coherence.Statements.Law

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

private def firstProj (d : Dim) (L : Side) (n : ℕ) (σ : Config d L) :
    Fin n → Spin (Torus d L) :=
  fun t => σ t.val

private lemma measurable_firstProj (d : Dim) (L : Side) (n : ℕ) :
    Measurable (firstProj d L n) := by
  refine measurable_pi_iff.mpr fun t => ?_
  exact measurable_pi_apply t.val

private lemma fill_firstProj (d : Dim) (L : Side) (n : ℕ) (σ : Config d L) (i : ℕ)
    (hi : i < n) : fill n (firstProj d L n σ) i = σ i := by
  simp [fill, firstProj, hi]

private lemma table_measurable (d : Dim) (L : Side) (n : ℕ) (F : Config d L → ℝ) :
    Measurable fun s : Fin n → Spin (Torus d L) => F (fill n s) :=
  measurable_of_countable _

private theorem coherenceFirstTable_proof : CoherenceFirstTableStatement := by
  intro d L n F hF
  have hFT : ∀ σ : Config d L, F σ = (fun s : Fin n → Spin (Torus d L) => F (fill n s))
      (firstProj d L n σ) :=
    fun σ => hF σ _ (fun i hi => (fill_firstProj d L n σ i hi).symm)
  have key : F = (fun s : Fin n → Spin (Torus d L) => F (fill n s)) ∘ firstProj d L n :=
    funext hFT
  have hmeas : Measurable F := by
    rw [key]
    exact (table_measurable d L n F).comp (measurable_firstProj d L n)
  obtain ⟨C, hC⟩ :=
    (Set.finite_range (fun s : Fin n → Spin (Torus d L) => ‖F (fill n s)‖)).bddAbove
  refine ⟨hmeas, C, fun σ => ?_⟩
  rw [hFT σ]
  exact hC (Set.mem_range_self (firstProj d L n σ))

public theorem CoherenceFirstTable : CoherenceFirstTableStatement :=
  coherenceFirstTable_proof

end Parisi

namespace Parisi.Coherence.Proofs

public theorem CoherenceFirstTable : Parisi.CoherenceFirstTableStatement :=
  _root_.Parisi.CoherenceFirstTable

end Parisi.Coherence.Proofs
