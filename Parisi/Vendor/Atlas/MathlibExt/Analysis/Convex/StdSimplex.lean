-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the Atlas simplex module, which credits source revision
`c3bae57ddba11aa34b3cbc61270f587aa4c40152`.

Introduced by Meta Muse, with principal content by Tsutomu Okano (@toskua).
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fin.SuccPred

@[expose] public section

namespace Convexity.StdSimplex

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]
variable {X Y : Type*}

@[simp]
theorem weights_iConvexComb_eq_sum (w : StdSimplex R X)
    (f : X → StdSimplex R Y) :
    (w.iConvexComb f).weights
      = w.weights.sum (fun x r => r • (f x).weights) := by
  simp [iConvexComb, Finsupp.sum_mapDomain_index, add_smul]

@[simp, nolint simpNF]
theorem weights_iConvexComb_apply [Fintype X] (w : StdSimplex R X)
    (f : X → StdSimplex R Y) (y : Y) :
    (w.iConvexComb f).weights y
      = ∑ x : X, w.weights x * (f x).weights y := by
  classical
  have hsum := weights_iConvexComb_eq_sum w f
  calc (w.iConvexComb f).weights y
      = (w.weights.sum (fun x r => r • (f x).weights)) y := by rw [hsum]
    _ = w.weights.sum (fun x r => (r • (f x).weights) y) := by
        rw [Finsupp.sum_apply]
    _ = w.weights.sum (fun x r => r * (f x).weights y) := by
        simp only [Finsupp.smul_apply, smul_eq_mul]
    _ = ∑ x : X, w.weights x * (f x).weights y := by
        rw [Finsupp.sum_fintype _ _ (fun x => by simp)]

section Sigma

variable {Y' : X → Type*}

noncomputable def sigma (w : StdSimplex R X)
    (f : (x : X) → StdSimplex R (Y' x)) :
    StdSimplex R (Sigma Y') :=
  w.iConvexComb (fun x => (f x).map (Sigma.mk x))

@[simp]
theorem sigma_apply (w : StdSimplex R X)
    (f : (x : X) → StdSimplex R (Y' x)) (p : Sigma Y') :
    (sigma w f).weights p = w.weights p.1 * (f p.1).weights p.2 := by
  obtain ⟨x, y⟩ := p
  classical
  have hweights : (sigma w f).weights
      = w.weights.sum
        (fun x' r => r • (((f x').map (Sigma.mk x')).weights)) := by
    simp only [sigma]
    exact weights_iConvexComb_eq_sum w _
  have happly : (sigma w f).weights (⟨x, y⟩ : Sigma Y')
      = w.weights.sum
        (fun x' r =>
          (r • (((f x').map (Sigma.mk x')).weights)) (⟨x, y⟩ : Sigma Y')) := by
    rw [hweights, Finsupp.sum_apply]
  have hsmul : (fun x' r =>
        (r • (((f x').map (Sigma.mk x')).weights)) (⟨x, y⟩ : Sigma Y'))
      = (fun x' r => r * (((f x').map (Sigma.mk x')).weights) (⟨x, y⟩ : Sigma Y')) := by
    funext x' r
    rw [Finsupp.smul_apply, smul_eq_mul]
  rw [happly, hsmul]
  have hfin : w.weights.sum
        (fun x' r => r * (((f x').map (Sigma.mk x')).weights) (⟨x, y⟩ : Sigma Y'))
      = w.weights.support.sum
        (fun x' => w.weights x' * (((f x').map (Sigma.mk x')).weights) (⟨x, y⟩ : Sigma Y')) :=
    rfl
  rw [hfin]
  rw [Finset.sum_eq_single x]
  · have hinj : Function.Injective (Sigma.mk x : Y' x → Sigma Y') := by
      intro y1 y2 h
      simpa using h
    rw [weights_map, Finsupp.mapDomain_apply_of_injective hinj]
  · intro x' _ hx'
    have hmem : (⟨x, y⟩ : Sigma Y') ∉ Set.range (Sigma.mk x' : Y' x' → Sigma Y') := by
      rintro ⟨y', h⟩
      have hfst : x' = x := by
        have hfst := congrArg Sigma.fst h
        simpa using hfst
      exact hx' hfst
    have hzero : ((((f x').map (Sigma.mk x')).weights) (⟨x, y⟩ : Sigma Y')) = 0 := by
      rw [weights_map]
      exact Finsupp.mapDomain_of_notMem_range _ _ hmem
    rw [hzero, mul_zero]
  · intro hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

end Sigma

noncomputable def prod (p : StdSimplex R X) (q : StdSimplex R Y) :
    StdSimplex R (X × Y) :=
  (sigma p (fun _ => q)).map (Equiv.sigmaEquivProd X Y)

@[simp]
theorem prod_apply (p : StdSimplex R X)
    (q : StdSimplex R Y) (x : X) (y : Y) :
    (prod p q).weights (x, y) = p.weights x * q.weights y := by
  classical
  have hsymm : (Equiv.sigmaEquivProd X Y).symm (x, y) = (⟨x, y⟩ : Sigma fun _ : X => Y) :=
    rfl
  calc (prod p q).weights (x, y)
      = ((sigma p (fun _ => q)).weights.mapDomain
          (Equiv.sigmaEquivProd X Y)) (x, y) := by rw [prod, weights_map]
    _ = (sigma p (fun _ => q)).weights
          ((Equiv.sigmaEquivProd X Y).symm (x, y)) := by
        rw [Finsupp.mapDomain_equiv_apply]
    _ = (sigma p (fun _ => q)).weights (⟨x, y⟩ : Sigma fun _ : X => Y) := by
        rw [hsymm]
    _ = p.weights x * q.weights y := by
        rw [sigma_apply]

section MapSupport

theorem weights_map_apply [Fintype X] [DecidableEq Y] (q : StdSimplex R X)
    (f : X → Y) (j : Y) :
    (q.map f).weights j
      = ∑ i ∈ Finset.univ.filter (fun i => f i = j), q.weights i := by
  classical
  rw [weights_map, Finsupp.mapDomain_fintype, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_filter]

theorem map_injective {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (map (R := R) f) := by
  intro a b hab
  have h : a.weights.mapDomain f = b.weights.mapDomain f := by
    have hcongr := congrArg StdSimplex.weights hab
    simpa [weights_map] using hcongr
  have hweights : a.weights = b.weights := Finsupp.mapDomain_injective hf h
  exact weights_inj.mp hweights

private theorem weights_map_pos_of_mem_range {f : X → Y}
    {q : StdSimplex R X} (hq : ∀ i, 0 < q.weights i) {j : Y} (hj : j ∈ Set.range f) :
    0 < (q.map f).weights j := by
  classical
  obtain ⟨i, hi⟩ := hj
  have hj_mem : j ∈ (q.map f).weights.support := by
    rw [weights_map, Finsupp.support_mapDomain_of_nonneg q.nonneg f]
    exact Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr (ne_of_gt (hq i)), hi⟩
  exact lt_of_le_of_ne (weights_nonneg (w := q.map f) j)
    (Ne.symm (Finsupp.mem_support_iff.mp hj_mem))

theorem map_surjective_pos {k n : ℕ} {f : Fin k → Fin (n + 1)}
    (hf : Function.Surjective f)
    {q : StdSimplex R (Fin k)} (hq : ∀ i, 0 < q.weights i)
    (j : Fin (n + 1)) :
    0 < (q.map f).weights j := by
  classical
  exact weights_map_pos_of_mem_range hq (hf j)

theorem exists_strictly_positive_preimage {n : ℕ}
    (p : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (k : ℕ) (f : Fin k → Fin (n + 1)),
      Function.Injective f ∧
        ∃ q : StdSimplex ℝ (Fin k), (∀ i, 0 < q.weights i) ∧ q.map f = p := by
  classical
  let s : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => p.weights i ≠ 0)
  have hs_mem : ∀ i : Fin (n + 1), i ∈ s ↔ p.weights i ≠ 0 := by
    intro i
    simp [s]
  have hs_nonempty : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : ∀ i : Fin (n + 1), p.weights i = 0 := by
      intro i
      by_contra hi
      have hi_mem : i ∈ s := by simp [s, hi]
      rw [h] at hi_mem
      exact Finset.notMem_empty i hi_mem
    have hsum : (∑ i : Fin (n + 1), p.weights i) = 0 :=
      Finset.sum_eq_zero (fun i _ => hall i)
    rw [total_of_fintype] at hsum
    exact one_ne_zero hsum
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let f : Fin s.card → Fin (n + 1) := fun i => (e i).val
  have hf : Function.Injective f := by
    intro a b hab
    have hsub : e a = e b := Subtype.val_injective hab
    exact e.injective hsub
  have hrange : Set.range f = ↑s := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hy
      have hmem : y ∈ s := hy
      refine ⟨e.symm ⟨y, hmem⟩, ?_⟩
      simp [f, e]
  have hmem_range : p ∈ Set.range (map f) := by
    rw [mem_range_map_iff]
    intro y hy
    have hy_not_mem : y ∉ s := by
      intro hmem
      have : y ∈ (↑s : Set (Fin (n + 1))) := hmem
      rw [← hrange] at this
      exact hy this
    have : ¬ (p.weights y ≠ 0) := by
      intro hne
      exact hy_not_mem ((hs_mem y).mpr hne)
    exact of_not_not this
  obtain ⟨q, hq⟩ := hmem_range
  refine ⟨s.card, f, hf, q, ?_, hq⟩
  intro i
  have hq_nonneg : 0 ≤ q.weights i := weights_nonneg i
  have hne : q.weights i ≠ 0 := by
    intro hzero
    have hfi_mem : f i ∈ s := (e i).property
    have hfi_ne : p.weights (f i) ≠ 0 := (hs_mem (f i)).mp hfi_mem
    have hp_eq : p.weights (f i) = q.weights i := by
      rw [← hq, weights_map, Finsupp.mapDomain_apply_of_injective hf]
    rw [hzero] at hp_eq
    exact hfi_ne hp_eq
  exact lt_of_le_of_ne hq_nonneg (Ne.symm hne)

theorem unique_preimage_of_injective {n k : ℕ} {f : Fin k → Fin (n + 1)}
    (hf : Function.Injective f) (p : StdSimplex ℝ (Fin (n + 1)))
    {q₁ q₂ : StdSimplex ℝ (Fin k)}
    (h₁ : q₁.map f = p) (h₂ : q₂.map f = p) :
    q₁ = q₂ := by
  have hmap_inj : Function.Injective (map (R := ℝ) f) := map_injective hf
  exact hmap_inj (by rw [h₁, h₂])

theorem range_eq_support_of_strictly_positive {n k : ℕ}
    {f : Fin k → Fin (n + 1)} (hf : Function.Injective f)
    {q : StdSimplex ℝ (Fin k)} (hq_pos : ∀ i, 0 < q.weights i)
    {p : StdSimplex ℝ (Fin (n + 1))} (hmap : q.map f = p) :
    Set.range f = {i | p.weights i ≠ 0} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    change p.weights (f i) ≠ 0
    rw [← hmap, weights_map, Finsupp.mapDomain_apply_of_injective hf]
    exact ne_of_gt (hq_pos i)
  · intro hy
    by_contra hy_not
    exact hy ((mem_range_map_iff f p).mp ⟨q, hmap⟩ y hy_not)

theorem range_eq_support_of_map_strictly_positive {n k : ℕ}
    {f : Fin k → Fin (n + 1)}
    {q : StdSimplex ℝ (Fin k)} (hq_pos : ∀ i, 0 < q.weights i) :
    Set.range f = {i | (q.map f).weights i ≠ 0} := by
  classical
  ext y
  constructor
  · intro hy
    exact ne_of_gt (weights_map_pos_of_mem_range hq_pos hy)
  · intro hy
    by_contra hy_not
    exact hy ((mem_range_map_iff f (q.map f)).mp ⟨q, rfl⟩ y hy_not)

theorem fin1_pos (p : StdSimplex ℝ (Fin 1)) (j : Fin 1) :
    0 < p.weights j := by
  have : Subsingleton (Fin 1) :=
    ⟨fun a b => Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)⟩
  have h : p.weights j = 1 := weights_apply_eq_one p j
  rw [h]
  norm_num

theorem face_factor_succAbove {n : ℕ}
    (p : StdSimplex ℝ (Fin (n + 2))) (j : Fin (n + 2))
    (hj : p.weights j = 0) :
    ∃ q : StdSimplex ℝ (Fin (n + 1)),
      StdSimplex.map (Fin.succAbove j) q = p := by
  have hmem : p ∈ Set.range (StdSimplex.map (Fin.succAbove j)) := by
    rw [mem_range_map_iff]
    intro a ha
    have hai : a = j := by
      by_contra hne
      apply ha
      obtain ⟨z, hz⟩ := (Fin.exists_succAbove_eq_iff).mpr hne
      exact ⟨z, hz⟩
    rw [hai]
    exact hj
  obtain ⟨q, hq⟩ := hmem
  exact ⟨q, hq⟩

end MapSupport

end Convexity.StdSimplex
open Topology

section ConvexStdSimplexFaceClosedEmbedding

namespace Convexity.StdSimplex

theorem isClosedEmbedding_map_succAbove {n : ℕ} (j : Fin (n + 2)) :
    IsClosedEmbedding (map (R := ℝ) (Fin.succAbove j : Fin (n + 1) → Fin (n + 2))) := by
  have hcont : Continuous (map (R := ℝ) (Fin.succAbove j : Fin (n + 1) → Fin (n + 2))) :=
    continuous_map ℝ _
  have hinj : Function.Injective (map (R := ℝ) (Fin.succAbove j : Fin (n + 1) → Fin (n + 2))) :=
    map_injective Fin.succAbove_right_injective
  have : CompactSpace (Convexity.StdSimplex ℝ (Fin (n + 1))) := inferInstance
  have : T2Space (Convexity.StdSimplex ℝ (Fin (n + 2))) :=
    (isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).t2Space
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hcont.isClosedMap

end Convexity.StdSimplex

end ConvexStdSimplexFaceClosedEmbedding
