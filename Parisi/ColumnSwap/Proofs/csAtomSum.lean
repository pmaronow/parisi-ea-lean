module
public import Parisi.ColumnSwap.Statements.Local

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private lemma csAS_list (n R k w : ℕ) (b s : Torus d L) (t : ℝ) (ht : 0 ≤ t)
    (G : Atom d L → Field d L) (l : List (Atom d L))
    (h : ∀ a ∈ l, (offsets b s a.offsets).card ≤ 2 * w ∧
      Rep n R k (((offsets b s a.offsets).card : ℝ) * (2 * |a.scalar| * t * 1)) (G a)) :
    ∃ V : Form d L, V.Valid n R ∧ V.width = k ∧
      V.mass ≤ 4 * (w : ℝ) * t * (l.map fun a => |a.scalar|).sum ∧
      V.value = fun σ z => (l.map fun a => G a σ z).sum := by
  induction l with
  | nil =>
    refine ⟨⟨k, []⟩, ?_, rfl, ?_, ?_⟩
    · intro a ha
      simp at ha
    · simp [Form.mass]
    · funext σ z
      simp [Form.value]
  | cons a l ih =>
    have hR := (h a (by simp)).2
    unfold Rep at hR
    obtain ⟨U, hUV, hUw, hUm, hUv⟩ := hR
    obtain ⟨V, hVV, hVw, hVm, hVv⟩ := ih (fun x hx => h x (by simp [hx]))
    have hc : ((offsets b s a.offsets).card : ℝ) ≤ 2 * (w : ℝ) := by
      exact_mod_cast (h a (by simp)).1
    have hnn : 0 ≤ 2 * |a.scalar| * t * 1 := by
      rw [mul_one]
      exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) ht
    have hmU : U.mass ≤ 4 * (w : ℝ) * t * |a.scalar| := by
      calc U.mass ≤ ((offsets b s a.offsets).card : ℝ) * (2 * |a.scalar| * t * 1) := hUm
        _ ≤ (2 * (w : ℝ)) * (2 * |a.scalar| * t * 1) :=
            mul_le_mul_of_nonneg_right hc hnn
        _ = 4 * (w : ℝ) * t * |a.scalar| := by ring
    refine ⟨⟨k, U.atoms ++ V.atoms⟩, ?_, rfl, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx' | hx'
      · have hv := hUV x hx'
        exact ⟨hv.1, hv.2.1, le_trans hv.2.2.1 hUw, hv.2.2.2⟩
      · have hv := hVV x hx'
        exact ⟨hv.1, hv.2.1, le_trans hv.2.2.1 (le_of_eq hVw), hv.2.2.2⟩
    · show ((U.atoms ++ V.atoms).map fun x => |x.scalar|).sum
          ≤ 4 * (w : ℝ) * t * ((a :: l).map fun x => |x.scalar|).sum
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, mul_add]
      have hU' : (U.atoms.map fun x => |x.scalar|).sum ≤ 4 * (w : ℝ) * t * |a.scalar| := hmU
      have hV' : (V.atoms.map fun x => |x.scalar|).sum
          ≤ 4 * (w : ℝ) * t * (l.map fun x => |x.scalar|).sum := hVm
      linarith
    · funext σ z
      have e1 : (U.atoms.map fun x => x.scalar * x.test (move σ z)).sum = G a σ z :=
        congrFun (congrFun hUv σ) z
      have e2 : (V.atoms.map fun x => x.scalar * x.test (move σ z)).sum
          = (l.map fun x => G x σ z).sum :=
        congrFun (congrFun hVv σ) z
      show ((U.atoms ++ V.atoms).map fun x => x.scalar * x.test (move σ z)).sum
          = ((a :: l).map fun x => G x σ z).sum
      rw [List.map_append, List.sum_append, e1, e2, List.map_cons, List.sum_cons]

public theorem csAtomSum : Parisi.csAtomSumStatement := by
  unfold Parisi.csAtomSumStatement
  intro d L n R k C b s t G ht hC hcard hG
  obtain ⟨V, hVV, hVw, hVm, hVv⟩ :=
    csAS_list n R k C.width b s t ht G C.atoms (fun a ha => ⟨hcard a ha, hG a ha⟩)
  have hm1 : (C.atoms.map fun a => |a.scalar|).sum ≤ 1 := hC
  have hwt : 0 ≤ 4 * (C.width : ℝ) * t := mul_nonneg (by positivity) ht
  have hfin : V.mass ≤ 4 * (C.width : ℝ) * t := by
    calc V.mass ≤ 4 * (C.width : ℝ) * t * (C.atoms.map fun a => |a.scalar|).sum := hVm
      _ ≤ 4 * (C.width : ℝ) * t * 1 := mul_le_mul_of_nonneg_left hm1 hwt
      _ = 4 * (C.width : ℝ) * t := mul_one _
  unfold Rep
  exact ⟨V, hVV, le_of_eq hVw, hfin, hVv⟩

end Parisi.ColumnSwap.Proofs
