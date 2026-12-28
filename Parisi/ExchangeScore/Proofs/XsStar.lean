module
public import Parisi.ExchangeScore.Statements.Rows

namespace Parisi.ExchangeScore.Proofs

open Parisi

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in

theorem edgeEntry_mk_of_symm (K : Profile V) (hK : ∀ i j, K i j = K j i) (a b : V)
    (h : ¬ (Sym2.mk a b).IsDiag) :
    edgeEntry K ⟨Sym2.mk a b, h⟩ = K a b := by
  have h2 : (K a b + K b a) / 2 = K a b := by
    rw [hK b a]
    ring
  simpa [edgeEntry, Sym2.lift_mk] using h2

theorem sum_out (K : Profile V) (x y a b : V)
    (ha : a ≠ x) (ha' : a ≠ y) (hb : b ≠ x) (hb' : b ≠ y) :
    (∑ z ∈ (Finset.univ.erase x).erase y, (K x z - K y z) *
        ((if Sym2.mk a b = Sym2.mk y z then (1 : ℝ) else 0) -
          (if Sym2.mk a b = Sym2.mk x z then (1 : ℝ) else 0))) = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  simp [ha, ha', hb, hb']

theorem sum_star_x (K : Profile V) (x y c : V) (hxy : x ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) :
    (∑ z ∈ (Finset.univ.erase x).erase y, (K x z - K y z) *
        ((if Sym2.mk x c = Sym2.mk y z then (1 : ℝ) else 0) -
          (if Sym2.mk x c = Sym2.mk x z then (1 : ℝ) else 0))) = K y c - K x c := by
  have hxy' : y ≠ x := fun h => hxy h.symm
  have hcx' : x ≠ c := fun h => hcx h.symm
  have hcy' : y ≠ c := fun h => hcy h.symm
  rw [Finset.sum_eq_single c]
  · simp [hxy, hcy, hcx']
  · intro z hz hzc
    have hzx : z ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
    have hzx' : x ≠ z := fun h => hzx h.symm
    have hzc' : c ≠ z := fun h => hzc h.symm
    simp [hxy, hzx', hcx, hcy, hzc']
  · intro hc
    exact (hc (by simp [hcx, hcy])).elim

theorem sum_star_y (K : Profile V) (x y c : V) (hxy : x ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) :
    (∑ z ∈ (Finset.univ.erase x).erase y, (K x z - K y z) *
        ((if Sym2.mk y c = Sym2.mk y z then (1 : ℝ) else 0) -
          (if Sym2.mk y c = Sym2.mk x z then (1 : ℝ) else 0))) = K x c - K y c := by
  have hxy' : y ≠ x := fun h => hxy h.symm
  have hcx' : x ≠ c := fun h => hcx h.symm
  have hcy' : y ≠ c := fun h => hcy h.symm
  rw [Finset.sum_eq_single c]
  · simp [hxy', hcx, hcy']
  · intro z hz hzc
    have hzy : z ≠ y := (Finset.mem_erase.1 hz).1
    have hzy' : y ≠ z := fun h => hzy h.symm
    have hzc' : c ≠ z := fun h => hzc h.symm
    simp [hxy', hzy', hzc']
  · intro hc
    exact (hc (by simp [hcx, hcy])).elim

theorem sum_pair_zero (K : Profile V) (x y : V) (hxy : x ≠ y) (a b : V)
    (hab : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :
    (∑ z ∈ (Finset.univ.erase x).erase y, (K x z - K y z) *
        ((if Sym2.mk a b = Sym2.mk y z then (1 : ℝ) else 0) -
          (if Sym2.mk a b = Sym2.mk x z then (1 : ℝ) else 0))) = 0 := by
  have hxy' : y ≠ x := fun h => hxy h.symm
  apply Finset.sum_eq_zero
  intro z hz
  have hzy : z ≠ y := (Finset.mem_erase.1 hz).1
  have hzx : z ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
  have hzx' : x ≠ z := fun h => hzx h.symm
  have hzy' : y ≠ z := fun h => hzy h.symm
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> subst ha <;> subst hb <;>
    simp [hxy, hxy', hzx', hzy']

theorem key (K : Profile V) (hK : ∀ i j, K i j = K j i) (x y : V) (hxy : x ≠ y)
    (a b : V) (hab : a ≠ b) :
    K (Equiv.swap x y a) (Equiv.swap x y b) - K a b =
      ∑ z ∈ (Finset.univ.erase x).erase y, (K x z - K y z) *
        ((if Sym2.mk a b = Sym2.mk y z then (1 : ℝ) else 0) -
          (if Sym2.mk a b = Sym2.mk x z then (1 : ℝ) else 0)) := by
  by_cases hax : a = x
  · by_cases hby : b = y
    · rw [hax, hby, Equiv.swap_apply_left, Equiv.swap_apply_right, hK y x, sub_self]
      exact (sum_pair_zero K x y hxy x y (Or.inl ⟨rfl, rfl⟩)).symm
    · have hbx : b ≠ x := fun h => hab (hax.trans h.symm)
      rw [hax, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbx hby,
        sum_star_x K x y b hxy hbx hby]
  by_cases hay : a = y
  · by_cases hbx : b = x
    · rw [hay, hbx, Equiv.swap_apply_left, Equiv.swap_apply_right, hK x y, sub_self]
      exact (sum_pair_zero K x y hxy y x (Or.inr ⟨rfl, rfl⟩)).symm
    · have hby : b ≠ y := fun h => hab (hay.trans h.symm)
      rw [hay, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hby,
        sum_star_y K x y b hxy hbx hby]
  by_cases hbx : b = x
  · rw [hbx, Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_left,
      show (Sym2.mk a x : Sym2 V) = Sym2.mk x a from Sym2.eq_swap,
      sum_star_x K x y a hxy hax hay, hK a y, hK a x]
  by_cases hby : b = y
  · rw [hby, Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_right,
      show (Sym2.mk a y : Sym2 V) = Sym2.mk y a from Sym2.eq_swap,
      sum_star_y K x y a hxy hax hay, hK a x, hK a y]
  rw [Equiv.swap_apply_of_ne_of_ne hax hay, Equiv.swap_apply_of_ne_of_ne hbx hby,
    sum_out K x y a b hax hay hbx hby, sub_self]

theorem edge_diff (K : Profile V) (hK : ∀ i j, K i j = K j i) (x y : V) (hxy : x ≠ y)
    (e : Edge V) :
    edgeEntry (fun z w => K (Equiv.swap x y z) (Equiv.swap x y w)) e - edgeEntry K e =
      ∑ z ∈ (Finset.univ.erase x).erase y, (K x z - K y z) *
        ((if e.val = Sym2.mk y z then (1 : ℝ) else 0) -
          (if e.val = Sym2.mk x z then (1 : ℝ) else 0)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.2 h)
    have hK' : ∀ i j, (fun z w => K (Equiv.swap x y z) (Equiv.swap x y w)) i j =
        (fun z w => K (Equiv.swap x y z) (Equiv.swap x y w)) j i :=
      fun i j => hK _ _
    rw [edgeEntry_mk_of_symm (fun z w => K (Equiv.swap x y z) (Equiv.swap x y w)) hK' a b he,
      edgeEntry_mk_of_symm K hK a b he]
    exact key K hK x y hxy a b hab

end Helpers

public theorem XsStar : Parisi.XsStarStatement := by
  intro d L hK p x s hs e
  have hxy : x ≠ x + s := by
    intro h
    apply hs
    simpa using h
  have hsw : Parisi.Spatial.swappedProfile x s 1 =
      fun z w => torusK d L (Equiv.swap x (x + s) z) (Equiv.swap x (x + s) w) := by
    funext z w
    simp [Parisi.Spatial.swappedProfile]
  simp only [xsSlope, xsVar, Sum.elim_inr, xsStar, xsExterior, xsDiff, xsHit, hsw]
  rw [← mul_sub, edge_diff (torusK d L) hK.1 x (x + s) hxy e]

end Parisi.ExchangeScore.Proofs
