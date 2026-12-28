module
public import Parisi.SwapRemainder.Statements.Law

namespace Parisi.SwapRemainder.Proofs

open MeasureTheory Set
open Parisi Parisi.Spatial

section SRFiberProof

variable {d : Dim} {L : Side} {n : ℕ}

private lemma srf_measurable_proj (n : ℕ) :
    Measurable (fun σ : Config d L => fun j : Fin n => σ j.val) :=
  Measurable.of_eval fun j : Fin n => measurable_pi_apply (j : ℕ)

private lemma srf_measurableSet_fiber (z : SRTuple d L n) :
    MeasurableSet (sRFiber z) := by
  have hS : MeasurableSet ({z} : Set (Fin n → Spin (Torus d L))) :=
    measurableSet_singleton z
  show MeasurableSet ((fun σ : Config d L => fun j : Fin n => σ j.val) ⁻¹' {z})
  exact srf_measurable_proj n hS

private lemma srf_first (z : SRTuple d L n) : First n (sRAtom z) := by
  classical
  intro σ τ h
  have hs : (fun j : Fin n => σ j.val) = (fun j : Fin n => τ j.val) :=
    funext fun j => h j.val j.isLt
  have hmem : σ ∈ sRFiber z ↔ τ ∈ sRFiber z := by
    show (fun j : Fin n => σ j.val) = z ↔ (fun j : Fin n => τ j.val) = z
    rw [hs]
  unfold sRAtom
  by_cases hσ : σ ∈ sRFiber z
  · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (hmem.mp hσ)]
  · rw [Set.indicator_of_notMem hσ,
      Set.indicator_of_notMem (fun h' => hσ (hmem.mpr h'))]

private lemma srf_bounds (z : SRTuple d L n) (σ : Config d L) :
    0 ≤ sRAtom z σ ∧ sRAtom z σ ≤ 1 := by
  classical
  unfold sRAtom
  by_cases hσ : σ ∈ sRFiber z
  · rw [Set.indicator_of_mem hσ]
    exact ⟨zero_le_one, le_refl _⟩
  · rw [Set.indicator_of_notMem hσ]
    exact ⟨le_refl _, zero_le_one⟩

private lemma srf_fill_entry (w : SRTuple d L n) (j : Fin n) :
    sRFill w j.val = w j := by
  show (if h : j.val < n then w ⟨j.val, h⟩ else fun _ => true) = w j
  simp [j.isLt]

private lemma srf_at_fill (z w : SRTuple d L n) :
    sRAtom z (sRFill w) = if w = z then 1 else 0 := by
  classical
  have hfun : (fun j : Fin n => sRFill w j.val) = w := funext (srf_fill_entry w)
  have hmem : sRFill w ∈ sRFiber z ↔ w = z := by
    show (fun j : Fin n => sRFill w j.val) = z ↔ w = z
    rw [hfun]
  unfold sRAtom
  by_cases hw : w = z
  · rw [Set.indicator_of_mem (hmem.mpr hw)]
    simp [hw]
  · rw [Set.indicator_of_notMem (fun h' => hw (hmem.mp h'))]
    simp [hw]

end SRFiberProof

public theorem SRFiber : Parisi.SRFiberStatement := by
  unfold SRFiberStatement
  intro d L n z
  exact ⟨srf_measurableSet_fiber z, srf_first z, srf_bounds z, srf_at_fill z⟩

end Parisi.SwapRemainder.Proofs
