module
public import Parisi.ColumnSwap.Statements.Shorten

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

private theorem act_add_mat {d : Dim} {L : Side} (M N : Mat d L) (v : Vec d L) :
    act (M + N) v = act M v + act N v := by
  funext x
  simp only [act, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem act_list_sum {d : Dim} {L : Side} (l : List (Mat d L)) (v : Vec d L) :
    act l.sum v = (l.map fun M => act M v).sum := by
  induction l with
  | nil =>
    funext x
    simp [act]
  | cons M l ih =>
    rw [List.sum_cons, act_add_mat, ih, List.map_cons, List.sum_cons]

private theorem collect_aux {d : Dim} {L : Side} (b s : Torus d L)
    (ψ : Form d L) (P : Node d L → Prop) (a : ℝ) (l : List (Cut d L)) :
    (∀ c ∈ l, ∃ (t : ℝ) (T : Node d L), |t| ≤ 4 * c.mid.width * a ∧ P T ∧
      ∀ σ z, act (piece b s σ true c) (ψ.value σ) z = t * result T σ z) →
    ∃ k : Kids d L, Parisi.Spatial.mass k ≤ 4 * ((l.map fun c => c.mid.width).sum : ℕ) * a ∧
      (∀ e ∈ k, P e.2) ∧ ∀ σ, act (pieces l b s σ true) (ψ.value σ) = combine k σ := by
  induction l with
  | nil =>
    intro _
    refine ⟨[], by simp [Parisi.Spatial.mass], by simp, fun σ => ?_⟩
    funext z
    simp [pieces, combine, Parisi.Spatial.evalList, act]
  | cons c l ih =>
    intro h
    obtain ⟨t, T, ht, hP, hact⟩ := h c (List.mem_cons_self)
    obtain ⟨k, hk, hPk, hEq⟩ := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    refine ⟨(t, T) :: k, ?_, ?_, ?_⟩
    · unfold Parisi.Spatial.mass at hk ⊢
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hre : 4 * ((c.mid.width : ℝ) + ((l.map fun c => c.mid.width).sum : ℕ)) * a =
          4 * (c.mid.width : ℝ) * a + 4 * ((l.map fun c => c.mid.width).sum : ℕ) * a := by
        ring
      rw [hre]
      have ht' : |t| ≤ 4 * (c.mid.width : ℝ) * a := ht
      linarith
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hP
      · exact hPk e he
    · intro σ
      funext z
      have hsplit : pieces (c :: l) b s σ true = piece b s σ true c + pieces l b s σ true := by
        simp only [pieces, List.map_cons, List.sum_cons]
      have h1 := hact σ z
      have h2 := congrFun (hEq σ) z
      rw [hsplit, act_add_mat, Pi.add_apply, h1, h2]
      simp [combine, Parisi.Spatial.evalList]

public theorem csCollect : Parisi.csCollectStatement := by
  unfold Parisi.csCollectStatement
  intro d L l b s ψ P a h
  exact collect_aux b s ψ P a l h

end Parisi.ColumnSwap.Proofs
