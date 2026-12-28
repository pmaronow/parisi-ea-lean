module
public import Parisi.PinProducts.Statements.Orders

namespace Parisi.PinProducts.Proofs

open Parisi
open Spatial

private theorem sum_ite_eq_one_of_unique {j : ℕ} {P : Fin j → Prop} [∀ l, Decidable (P l)]
    {l₀ : Fin j} (h₀ : P l₀) (hu : ∀ m, P m → m = l₀) :
    (∑ l, if P l then (1:ℕ) else 0) = 1 := by
  rw [Finset.sum_eq_single l₀]
  · simp [h₀]
  · intro m _ hm
    have hn : ¬ P m := fun h => hm (hu m h)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_univ l₀) h

private theorem sum_ite_eq_zero_of_none {j : ℕ} {P : Fin j → Prop} [∀ l, Decidable (P l)]
    (h : ∀ l, ¬ P l) : (∑ l, if P l then (1:ℕ) else 0) = 0 :=
  Finset.sum_eq_zero fun l _ => by simp [h l]

private theorem two_le_sum_ite {j : ℕ} {P : Fin j → Prop} [∀ l, Decidable (P l)]
    {l m : Fin j} (hlm : l ≠ m) (hl : P l) (hm : P m) :
    2 ≤ ∑ k, if P k then (1:ℕ) else 0 := by
  have h2 : (∑ k ∈ ({l, m} : Finset (Fin j)), if P k then (1:ℕ) else 0) = 2 := by
    rw [Finset.sum_pair hlm]
    simp [hl, hm]
  rw [← h2]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem index_le_one {d : Dim} {L : Side} (B U : Finset (Torus d L)) (x : B) :
    PP.index B U x ≤ 1 := by
  unfold PP.index
  split_ifs <;> norm_num

public theorem PPCoverTest : Parisi.PPCoverTestStatement := by
  unfold Parisi.PPCoverTestStatement
  intro d L B U hUB j D
  constructor
  ·
    intro h
    have key : ∀ (y : Torus d L) (hy : y ∈ B),
        (∑ l, if y ∈ (D l).val then (1:ℕ) else 0) = PP.index B U ⟨y, hy⟩ :=
      fun y hy => h ⟨y, hy⟩
    refine ⟨fun l => (D l).2.2, ?_, ?_⟩
    · intro l m hlm
      refine Finset.disjoint_left.2 fun y hl hm => ?_
      have hyB : y ∈ B := (D l).2.1 hl
      have hk := key y hyB
      have h2 := two_le_sum_ite (P := fun l' => y ∈ (D l').val) hlm hl hm
      have h1 := index_le_one B U ⟨y, hyB⟩
      omega
    · refine Finset.ext fun y => ?_
      simp only [PP.total, PP.sets, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l, hl⟩
        have hyB : y ∈ B := (D l).2.1 hl
        have hk := key y hyB
        by_contra hU
        have hidx : PP.index B U ⟨y, hyB⟩ = 0 := by
          simp [PP.index, hU]
        have h0 := Finset.sum_eq_zero_iff.1 (hk.trans hidx) l (Finset.mem_univ l)
        simp [hl] at h0
      · intro hyU
        have hyB : y ∈ B := hUB hyU
        have hk := key y hyB
        have hidx : PP.index B U ⟨y, hyB⟩ = 1 := by
          simp [PP.index, hyU]
        by_contra hne
        have h0 : (∑ l, if y ∈ (D l).val then (1:ℕ) else 0) = 0 :=
          sum_ite_eq_zero_of_none fun l hl => hne ⟨l, hl⟩
        omega
  ·
    rintro ⟨hne, hdisj, htot⟩
    have hmem : ∀ z : Torus d L, z ∈ U ↔ ∃ l, z ∈ (D l).val := by
      intro z
      rw [← htot]
      simp only [PP.total, PP.sets, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rintro ⟨y, hyB⟩
    show (∑ l, if y ∈ (D l).val then (1:ℕ) else 0) = PP.index B U ⟨y, hyB⟩
    by_cases hU : y ∈ U
    · obtain ⟨l₀, hl₀⟩ := (hmem y).1 hU
      have hu : ∀ m, y ∈ (D m).val → m = l₀ := by
        intro m hm
        by_contra hne'
        exact Finset.disjoint_left.1 (hdisj m l₀ hne') hm hl₀
      have hidx : PP.index B U ⟨y, hyB⟩ = 1 := by
        simp [PP.index, hU]
      rw [hidx]
      exact sum_ite_eq_one_of_unique (P := fun l => y ∈ (D l).val) hl₀ hu
    · have hn : ∀ l, ¬ (y ∈ (D l).val) := fun l hl => hU ((hmem y).2 ⟨l, hl⟩)
      have hidx : PP.index B U ⟨y, hyB⟩ = 0 := by
        simp [PP.index, hU]
      rw [hidx]
      exact sum_ite_eq_zero_of_none hn

end Parisi.PinProducts.Proofs
