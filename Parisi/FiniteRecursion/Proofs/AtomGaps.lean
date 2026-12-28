module
public import Parisi.FiniteRecursion.Statements.Scalar

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Set
open Parisi.Cascade

private lemma finiteLaw_of_atomic {ν : OrderLaw} {r : ℕ} {q : Fin (r+1) → UnitQ}
    (h : AtomicGrid ν q) : finiteLaw ν := by
  obtain ⟨_, _, hae⟩ := h
  refine ⟨Finset.univ.image q, ?_⟩
  filter_upwards [hae] with y hy
  obtain ⟨i, rfl⟩ := hy
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩

private lemma ae_first {ν : OrderLaw} {r : ℕ} {q : Fin (r+1) → UnitQ}
    (h : AtomicGrid ν q) : ∀ᵐ y ∂ν.toMeasure, (q 0).val ≤ y.val := by
  obtain ⟨hmono, _, hae⟩ := h
  filter_upwards [hae] with y hy
  obtain ⟨j, rfl⟩ := hy
  exact hmono.monotone (Fin.zero_le j)

private lemma ae_gap {ν : OrderLaw} {r : ℕ} {q : Fin (r+1) → UnitQ}
    (h : AtomicGrid ν q) (i : Fin r) :
    ∀ᵐ y ∂ν.toMeasure, y.val ≤ (q i.castSucc).val ∨ (q i.succ).val ≤ y.val := by
  obtain ⟨hmono, _, hae⟩ := h
  filter_upwards [hae] with y hy
  obtain ⟨j, rfl⟩ := hy
  by_cases hj : j ≤ i.castSucc
  · exact Or.inl (hmono.monotone hj)
  · right
    have hij : i.succ ≤ j := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, not_le] at hj ⊢
      omega
    exact hmono.monotone hij

private lemma ae_le_last {ν : OrderLaw} {r : ℕ} {q : Fin (r+1) → UnitQ}
    (h : AtomicGrid ν q) : ∀ᵐ y ∂ν.toMeasure, y.val ≤ (q (Fin.last r)).val := by
  obtain ⟨hmono, _, hae⟩ := h
  filter_upwards [hae] with y hy
  obtain ⟨j, rfl⟩ := hy
  exact hmono.monotone (Fin.le_last j)

private lemma cumulative_eq_levels (ν : OrderLaw) (c : UnitQ) :
    cumulative ν c.val = ν.toMeasure.real (Iic c) := by
  unfold cumulative
  congr 1

private lemma cumulative_eq_one {ν : OrderLaw} {s : ℝ}
    (h : ∀ᵐ y ∂ν.toMeasure, y.val ≤ s) : cumulative ν s = 1 := by
  unfold cumulative
  have hset : {x : UnitQ | x.val ≤ s} =ᵐ[ν.toMeasure] (univ : Set UnitQ) := by
    filter_upwards [h] with y hy
    simp [hy]
  rw [measureReal_congr hset]
  simp

public theorem AtomGaps : Parisi.FiniteRecursion.AtomGapsStatement := by
  intro hNoMass hFirst ν r q hq
  refine ⟨finiteLaw_of_atomic hq, ?_, ?_, ?_⟩
  · intro s hs
    exact hFirst ν (q 0).val (ae_first hq) s hs
  · intro i s hs
    rw [hNoMass ν (q i.castSucc).val (q i.succ).val (ae_gap hq i) s hs]
    exact cumulative_eq_levels ν (q i.castSucc)
  · intro s hs
    exact cumulative_eq_one ((ae_le_last hq).mono fun y hy => hy.trans hs.1)

end Parisi.FiniteRecursion.Proofs
