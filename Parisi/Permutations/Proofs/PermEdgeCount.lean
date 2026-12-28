module
public import Parisi.Permutations.Statements.Rate

namespace Parisi.Permutations.Proofs

private lemma pair_filter_eq {V : Type} [Fintype V] [DecidableEq V] (a b : V) :
    (Finset.univ.filter (fun x : V × V => Sym2.mk x.1 x.2 = Sym2.mk a b)) = {(a, b), (b, a)} := by
  ext ⟨i, j⟩
  simp

private lemma pair_count {V : Type} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b) :
    (∑ i : V, ∑ j : V, if Sym2.mk i j = Sym2.mk a b then (1 : ℝ) else 0) = 2 := by
  have hsum : (∑ i : V, ∑ j : V, if Sym2.mk i j = Sym2.mk a b then (1 : ℝ) else 0)
      = ∑ x : V × V, if Sym2.mk x.1 x.2 = Sym2.mk a b then (1 : ℝ) else 0 :=
    (Fintype.sum_prod_type'
      (fun i j => if Sym2.mk i j = Sym2.mk a b then (1 : ℝ) else 0)).symm
  have hne : ((a, b) : V × V) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
  rw [hsum, Finset.sum_boole, pair_filter_eq a b, Finset.card_pair hne]
  norm_num

public theorem PermEdgeCount : Parisi.PermEdgeCountStatement := by
  intro V _ _ e
  obtain ⟨x, hx⟩ := Sym2.mk_surjective e.val
  obtain ⟨a, b⟩ := x
  have hx' : Sym2.mk a b = e.val := hx
  have hab : a ≠ b := by
    intro h
    have hdiag : (Sym2.mk a b).IsDiag := Sym2.mk_isDiag_iff.mpr h
    rw [hx'] at hdiag
    exact e.property hdiag
  rw [← hx']
  exact pair_count hab

end Parisi.Permutations.Proofs
