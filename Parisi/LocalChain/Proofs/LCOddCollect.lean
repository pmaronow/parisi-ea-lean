module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem collect_sum_half (as : List (Atom d L)) (u v : Atom d L → ℝ) :
    ((as.map fun a => a.scalar * u a).sum - (as.map fun a => a.scalar * v a).sum) / 2 =
      (as.map fun a => a.scalar * ((u a - v a) / 2)).sum := by
  induction as with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

private theorem collect_projection_eq (ψ : Form d L) (r : Torus d L) :
    LCOddProjection ψ r = fun σ y => (ψ.atoms.map fun a => LCOddHalf a r σ y).sum := by
  funext σ y
  simp only [LCOddProjection, LCOddHalf, Form.value]
  exact collect_sum_half ψ.atoms (fun a => a.test (move σ y))
    (fun a => a.test (move (flipped σ (y + y + r)) y))

private theorem collect_list (n R w : ℕ) (r : Torus d L) (as : List (Atom d L))
    (h : ∀ a ∈ as, LCOddRep n R w r (|a.scalar| * (a.offsets.card : ℝ)) (LCOddHalf a r)) :
    LCOddRep n R w r ((as.map fun a => |a.scalar| * (a.offsets.card : ℝ)).sum)
      (fun σ y => (as.map fun a => LCOddHalf a r σ y).sum) := by
  induction as with
  | nil =>
    unfold LCOddRep
    refine ⟨[], ?_, ?_, ?_⟩
    · simp [Parisi.Spatial.mass]
    · intro σ y
      simp [Parisi.Spatial.evalList]
    · intro t ht
      simp at ht
  | cons a t ih =>
    have hA := h a (by simp)
    have hT := ih (fun b hb => h b (by simp [hb]))
    unfold LCOddRep at hA hT ⊢
    obtain ⟨la, hma, hfa, hga⟩ := hA
    obtain ⟨lt, hmt, hft, hgt⟩ := hT
    refine ⟨la ++ lt, ?_, ?_, ?_⟩
    · have hsum := add_le_add hma hmt
      simp only [Parisi.Spatial.mass, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at hsum ⊢
      linarith
    · intro σ y
      have h1 := hfa σ y
      have h2 := hft σ y
      simp only [Parisi.Spatial.evalList, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at h1 h2 ⊢
      linarith
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hga t ht
      · exact hgt t ht

public theorem LCOddCollect : Parisi.LCOddCollectStatement := by
  intro d L n R ψ r h
  rw [collect_projection_eq ψ r]
  unfold LCOddCostOf
  exact collect_list n R ψ.width r ψ.atoms h

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddCollect : Parisi.LCOddCollectStatement :=
  Parisi.LocalChain.Proofs.LCOddCollect
