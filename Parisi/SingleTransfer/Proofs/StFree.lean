module
public import Parisi.SingleTransfer.Statements.Symmetry

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.ST

private theorem torusDist_symm' {d : Dim} {L : Side} (x y : Torus d L) :
    torusDist y x = torusDist x y := by
  unfold torusDist
  exact Finset.sum_congr rfl fun i _ => min_comm _ _

private theorem neighbor_rep {d : Dim} {L : Side} (x y : Torus d L)
    (hy : y ∈ (neighbors x).val) :
    ∃ (z : Torus d L) (i : Axis d), s(x, y) = s(z, z + (axis i : Torus d L)) := by
  unfold neighbors at hy
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
  rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨x, i, rfl⟩
  · refine ⟨x - (axis i : Torus d L), i, ?_⟩
    rw [sub_add_cancel, Sym2.eq_swap]

private theorem entry_pos_dist {d : Dim} {L : Side} (x y : Torus d L)
    (hxy : ¬ (s(x, y) : Sym2 (Torus d L)).IsDiag)
    (hpos : 0 < edgeEntry (torusK d L) ⟨s(x, y), hxy⟩) :
    torusDist x y = 1 := by
  have hE : edgeEntry (torusK d L) ⟨s(x, y), hxy⟩ =
      (torusK d L x y + torusK d L y x) / 2 := rfl
  rw [hE] at hpos
  by_contra hne
  have h1 : torusK d L x y = 0 := by simp [torusK, hne]
  have h2 : torusK d L y x = 0 := by simp [torusK, torusDist_symm', hne]
  rw [h1, h2] at hpos
  norm_num at hpos

private theorem sym2_rep {d : Dim} {L : Side}
    (hnb : ∀ x y : Torus d L, torusDist x y = 1 → y ∈ (neighbors x).val)
    (q : Sym2 (Torus d L)) :
    ∀ hq : ¬ q.IsDiag, 0 < edgeEntry (torusK d L) ⟨q, hq⟩ →
      ∃ (z : Torus d L) (i : Axis d), q = s(z, z + (axis i : Torus d L)) := by
  induction q with
  | h x y =>
    intro hq hE
    exact neighbor_rep x y (hnb x y (entry_pos_dist x y hq hE))

private theorem edge_rep_of_pos {d : Dim} {L : Side} (p : Parameters)
    (hnb : ∀ x y : Torus d L, torusDist x y = 1 → y ∈ (neighbors x).val)
    (e : Edge (Torus d L)) (h : 0 < amplitudes p (torusK d L) (Sum.inr e)) :
    ∃ (z : Torus d L) (i : Axis d), e.val = s(z, z + (axis i : Torus d L)) := by
  have hE : 0 < edgeEntry (torusK d L) e := by
    simp only [amplitudes, Sum.elim_inr] at h
    have h' := Real.sqrt_pos.mp h
    by_contra hneg
    have hneg' := not_lt.mp hneg
    have ht := p.ht
    nlinarith
  exact sym2_rep hnb e.val e.property hE

private theorem edge_shift_injective {d : Dim} {L : Side}
    (hinj : Function.Injective (fun z : Torus d L × Axis d => s(z.1, z.1 + axis z.2)))
    (e : Edge (Torus d L)) (z : Torus d L) (i : Axis d)
    (he : e.val = s(z, z + (axis i : Torus d L))) :
    Function.Injective (fun a : Torus d L => shiftCol a (Sum.inr e)) := by
  intro a b hab
  have h1 : Sym2.map (a + ·) e.val = Sym2.map (b + ·) e.val := by
    have h := congrArg Subtype.val (Sum.inr_injective hab)
    exact h
  rw [he, Sym2.map_mk, Sym2.map_mk] at h1
  have h2 : s(a + z, a + z + (axis i : Torus d L)) = s(b + z, b + z + (axis i : Torus d L)) := by
    simpa only [add_assoc] using h1
  have h3 : (a + z, i) = (b + z, i) := hinj h2
  have h4 : a + z = b + z := congrArg Prod.fst h3
  exact add_right_cancel h4

private theorem vertex_shift_injective {d : Dim} {L : Side} (x : Torus d L) :
    Function.Injective (fun a : Torus d L => shiftCol a (Sum.inl x)) := by
  intro a b hab
  have h : a + x = b + x := Sum.inl_injective hab
  exact add_right_cancel h

public theorem StFree : Parisi.StFreeStatement := by
  unfold Parisi.StFreeStatement
  intro hG p d L Z hZ
  unfold Parisi.Contracts.GeometryStatement at hG
  unfold Parisi.ST.Active at hZ
  unfold Parisi.ST.FreeOn
  obtain ⟨-, -, -, hnbs, -, -, -, hinj⟩ := (hG d).2.2 L
  have hnb : ∀ x y : Torus d L, torusDist x y = 1 → y ∈ (neighbors x).val :=
    fun x y h => ((hnbs x).2 y).mpr h
  intro i hi
  cases i with
  | inl x => exact vertex_shift_injective x
  | inr e =>
    obtain ⟨z, j, he⟩ := edge_rep_of_pos p hnb e (hZ (Sum.inr e) hi)
    exact edge_shift_injective hinj e z j he

end Parisi.SingleTransfer.Proofs
