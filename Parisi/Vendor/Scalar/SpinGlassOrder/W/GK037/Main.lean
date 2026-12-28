-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK037

open SpinGlass SpinGlass.BP.GRID0 SpinGlass.BP.GK

private theorem sum_fin_split {M : Type} [AddCommMonoid M] {k m : ℕ} (hk : k = m + 1)
    (f : Fin k → M) :
    ∑ j, f j = f ⟨0, by omega⟩ + ∑ j : Fin m, f ⟨j.val + 1, by omega⟩ := by
  subst hk
  exact Fin.sum_univ_succ f

private theorem prod_fin_split {M : Type} [CommMonoid M] {k m : ℕ} (hk : k = m + 1)
    (f : Fin k → M) :
    ∏ j, f j = f ⟨0, by omega⟩ * ∏ j : Fin m, f ⟨j.val + 1, by omega⟩ := by
  subst hk
  exact Fin.prod_univ_succ f

private theorem filter_gt_getElem : ∀ (L : List ℝ) (i : ℕ) (hi : i < L.length),
    L.Pairwise (· < ·) → L.filter (fun s ↦ decide (L[i] < s)) = L.drop (i + 1)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, 0, _, hp => by
      have hgt : ∀ s ∈ rest, a < s := (List.pairwise_cons.mp hp).1
      have hfilter : rest.filter (fun s ↦ decide (a < s)) = rest :=
        List.filter_eq_self.mpr fun s hs ↦ decide_eq_true (hgt s hs)
      simp [hfilter]
  | a :: rest, i + 1, hi, hp => by
      have hgt : ∀ s ∈ rest, a < s := (List.pairwise_cons.mp hp).1
      have hi' : i < rest.length := by simpa using hi
      have hmem : rest[i] ∈ rest := List.getElem_mem hi'
      have hneg : ¬ (rest[i] < a) := not_lt.mpr (le_of_lt (hgt _ hmem))
      have ih := filter_gt_getElem rest i hi' (List.pairwise_cons.mp hp).2
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true_eq]
      rw [ite_eq_right hneg, ih, List.drop_succ_cons]

private theorem getD_getElem {L : List ℝ} {i : ℕ} (h : i < L.length) :
    (L[i]?).getD 0 = L[i] := by
  simp [h]

private theorem rawField_expand {V : Type} [Fintype V] (p : Trial V) (m : ℕ)
    (hk : p.levels.length = m + 1) (z : p.Noise → ℝ) (q : ℝ) (i : V) :
    p.rawField z q i =
      (if p.levels[0]'(by omega) ≤ q then
          Real.sqrt p.variances.2.2 * z (.inr (⟨0, by omega⟩, i)) else 0) +
      ∑ j : Fin m, (if p.levels[j.val + 1]'(by omega) ≤ q then
          Real.sqrt (p.variances.2.1 *
              (p.levels[j.val + 1]'(by omega) - p.levels[j.val]'(by omega))) *
            z (.inr (⟨j.val + 1, by omega⟩, i))
        else 0) := by
  unfold Trial.rawField
  rw [sum_fin_split hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.val < p.levels.length := by have := j.isLt; omega
  simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, getD_getElem hj]
  rfl

private theorem recordedField_apply {V : Type} [Fintype V] (c : ℝ) (levels : List ℝ)
    (x : V → ℝ) (zz : Fin (levels.length - 1) → V → ℝ) (k : ℕ) (i : V) :
    recordedField c levels x zz k i =
      x i + ∑ j : Fin (levels.length - 1), (if j.val < k then
        Real.sqrt (c * ((levels[j.val + 1]?).getD 0 - (levels[j.val]?).getD 0)) * zz j i
        else 0) := by
  unfold recordedField
  rw [Pi.add_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j.val < k <;> simp [h]

theorem main : PathRawEvaluation := by
  intro V _ p hp z
  have hgrid : IsTrialGrid p.law p.levels := hp.2.2
  obtain ⟨hhead, hlast, hpair, -⟩ := hgrid
  have hne : p.levels ≠ [] := by
    intro h; simp [h] at hhead
  have hpos : 0 < p.levels.length := List.length_pos_iff.mpr hne
  have hk : p.levels.length = (p.levels.length - 1) + 1 := by omega

  have hL0 : p.levels[0]'hpos = 0 := by
    have h := hhead
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at h
    exact Option.some_injective _ h
  have hL1 : p.levels[p.levels.length - 1]'(by omega) = 1 := by
    have h := hlast
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have hlt : ∀ (i j : ℕ) (hi : i < p.levels.length) (hj : j < p.levels.length),
      i < j → p.levels[i] < p.levels[j] :=
    fun i j hi hj hij ↦ List.pairwise_iff_getElem.mp hpair i j hi hj hij
  have hle : ∀ (i j : ℕ) (hi : i < p.levels.length) (hj : j < p.levels.length),
      i ≤ j → p.levels[i] ≤ p.levels[j] := by
    intro i j hi hj hij
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact le_of_lt (hlt i j hi hj h)
    · subst h; exact le_rfl

  have hsel : ∀ (j' : Fin (p.levels.length - 1)) (j : Fin p.levels.length),
      p.levels[j'.val + 1]'(by have := j'.isLt; omega) ≤ p.levels[j] ↔ j'.val < j.val := by
    intro j' j
    have hj'1 : j'.val + 1 < p.levels.length := by have := j'.isLt; omega
    constructor
    · intro h
      by_contra hc
      have hlt' := hlt j.val (j'.val + 1) j.isLt hj'1 (by omega)
      exact absurd h (not_le.mpr hlt')
    · intro h
      exact hle _ _ hj'1 j.isLt (by omega)

  have hzero : ∀ i : V, p.rawField z 0 i = Real.sqrt p.variances.2.2 * z (.inr (⟨0, hpos⟩, i)) := by
    intro i
    rw [rawField_expand p _ hk z 0 i, ite_eq_left hL0.le, Finset.sum_eq_zero, add_zero]
    intro j' _
    have hpos' := hlt 0 (j'.val + 1) hpos (by have := j'.isLt; omega) (by omega)
    rw [hL0] at hpos'
    exact ite_eq_right (not_le.mpr hpos')

  have part1 : ∀ j : Fin p.levels.length, p.rawField z p.levels[j] =
      recordedField p.variances.2.1 p.levels (fieldValue (pathNoiseBlocks p z).1)
        (pathNoiseBlocks p z).2 j.val := by
    intro j
    funext i
    have hx : fieldValue (pathNoiseBlocks p z).1 = p.rawField z 0 := rfl
    have h0j : p.levels[0]'hpos ≤ p.levels[j] := hle 0 j.val hpos j.isLt (Nat.zero_le _)
    rw [hx, recordedField_apply, rawField_expand p _ hk z (p.levels[j]) i, hzero i,
      ite_eq_left h0j]
    congr 1
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hj'1 : j'.val + 1 < p.levels.length := by have := j'.isLt; omega
    have hj' : j'.val < p.levels.length := by omega
    rw [getD_getElem hj'1, getD_getElem hj']
    simp only [hsel j' j]
    rfl

  have hXk : ∀ (k : ℕ) (hk' : k < p.levels.length),
      recordedField p.variances.2.1 p.levels (fieldValue (pathNoiseBlocks p z).1)
        (pathNoiseBlocks p z).2 k = p.rawField z (p.levels[k]) :=
    fun k hk' ↦ (part1 ⟨k, hk'⟩).symm

  have htail : ∀ (i : ℕ) (hi : i < p.levels.length),
      p.levels.filter (fun r ↦ decide (p.levels[i] < r)) = p.levels.drop (i + 1) :=
    fun i hi ↦ filter_gt_getElem p.levels i hi hpair
  have hdrop : ∀ (i : ℕ) (hi : i < p.levels.length),
      p.levels.drop i = p.levels[i] :: p.levels.drop (i + 1) :=
    fun i hi ↦ List.drop_eq_getElem_cons hi
  have hXk' : ∀ (k : ℕ) (hk' : k < p.levels.length),
      recordedField p.variances.2.1 p.levels (fieldValue (pathNoiseBlocks p z).1)
        (pathNoiseBlocks p z).2 k = p.rawField z (p.levels[k]) :=
    fun k hk' ↦ (part1 ⟨k, hk'⟩).symm
  have part2 : ∀ σ : Config V, p.pathWeight z σ = recordedPathWeight
      (fun e ↦ (pathNoiseBlocks p z).1 (.inl e)) p.variances.2.1 p.law p.levels
      (fieldValue (pathNoiseBlocks p z).1) (pathNoiseBlocks p z).2 σ := by
    intro σ
    have hlast' : recordedField p.variances.2.1 p.levels (fieldValue (pathNoiseBlocks p z).1)
        (pathNoiseBlocks p z).2 (p.levels.length - 1) = p.rawField z 1 := by
      rw [hXk' (p.levels.length - 1) (by omega), hL1]
    unfold Trial.pathWeight recordedPathWeight
    dsimp only
    rw [hlast']
    conv_lhs => rw [prod_fin_split hk]
    congr 1
    · simp only [↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun j' _ ↦ ?_
      have hj'1 : j'.val + 1 < p.levels.length := by have := j'.isLt; omega
      have hj' : j'.val < p.levels.length := by have := j'.isLt; omega
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
        getD_getElem hj'1, getD_getElem hj', Fin.getElem_fin, Trial.potential, Trial.tailAt,
        htail (j'.val + 1) hj'1, htail j'.val hj', hdrop (j'.val + 1) hj'1,
        hXk' (j'.val + 1) hj'1, hXk' j'.val hj']
      rfl
  refine ⟨part1, fun σ ↦ part2 σ⟩

end SpinGlass.W.GK037
