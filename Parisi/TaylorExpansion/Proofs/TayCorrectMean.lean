module
public import Parisi.TaylorExpansion.Statements.Errors

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private theorem move_zero_right {d : Dim} {L : Side} (σ : Config d L) :
    move σ 0 = σ := by
  funext i z
  simp [move]

private theorem value_move {d : Dim} {L : Side} (U : Form d L) (σ : Config d L)
    (x : Torus d L) : U.value (move σ x) 0 = U.value σ x := by
  simp only [Form.value, move_zero_right]

private theorem moves_scale {d : Dim} {L : Side} (U : Form d L) (c : ℝ) :
    tayMoves (fun (σ : Config d L) (x : Torus d L) => U.value σ x / c) := by
  unfold tayMoves
  intro σ x
  simp only [value_move]

private theorem first_div {d : Dim} {L : Side} {n : ℕ} {F : Test d L} (h : First n F)
    (c : ℝ) : First n (fun σ => F σ / c) :=
  fun σ τ hst => by simp only [h σ τ hst]

private theorem expect_div {d : Dim} {L : Side} (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (F : Test d L) (c : ℝ) :
    expect p i B (fun σ => F σ / c) = expect p i B F / c := by
  simp only [expect, markedAverage, MeasureTheory.integral_div]

public theorem TayCorrectMean : Parisi.TayCorrectMeanStatement := by
  unfold Parisi.TayCorrectMeanStatement
  intro p d L hSl hL hSt i B q R f U a hf hU hbd
  have : Nonempty (Torus d L) := ⟨fun _ => 0⟩
  obtain ⟨hFF, -, -⟩ := hSl
  have hUF : FieldFirst q U.value := hFF U q R hU
  have hlin : ∀ x : Torus d L, ∃ E : Test d L →ₗ[ℝ] ℝ,
      (∀ V, First q V → E V = expect p i (shiftPins x B) V) ∧
      (∀ (V : Test d L) (c : ℝ), (∀ σ, |V σ| ≤ c) → |E V| ≤ c) :=
    fun x => hL i (shiftPins x B) q
  choose E hE1 hE2 using hlin

  have hpt : ∀ x : Torus d L,
      |expect p i (shiftPins x B) (fun σ => f σ x) -
        expect p i (shiftPins x B) (fun σ => U.value σ x / (d.val : ℝ))| ≤ a := by
    intro x
    have hfx : First q (fun σ => f σ x) := hf x
    have hgx : First q (fun σ => U.value σ x / (d.val : ℝ)) := first_div (hUF x) _
    have hsub : E x (fun σ => f σ x - U.value σ x / (d.val : ℝ)) =
        E x (fun σ => f σ x) - E x (fun σ => U.value σ x / (d.val : ℝ)) :=
      map_sub (E x) (fun σ => f σ x) (fun σ => U.value σ x / (d.val : ℝ))
    rw [hE1 x _ hfx, hE1 x _ hgx] at hsub
    rw [← hsub]
    exact hE2 x _ a (fun σ => hbd σ x)

  have hdiff : tayAverage p i B f - tayAverage p i B (fun σ x => U.value σ x / (d.val : ℝ)) =
      (∑ x : Torus d L, (expect p i (shiftPins x B) (fun σ => f σ x) -
        expect p i (shiftPins x B) (fun σ => U.value σ x / (d.val : ℝ)))) /
        (Fintype.card (Torus d L) : ℝ) := by
    simp only [tayAverage, mean]
    rw [Finset.sum_sub_distrib, div_sub_div_same]
  have hcard : (0 : ℝ) < (Fintype.card (Torus d L) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : |∑ x : Torus d L, (expect p i (shiftPins x B) (fun σ => f σ x) -
        expect p i (shiftPins x B) (fun σ => U.value σ x / (d.val : ℝ)))| ≤
      (Fintype.card (Torus d L) : ℝ) * a := by
    have h1 : |∑ x : Torus d L, (expect p i (shiftPins x B) (fun σ => f σ x) -
        expect p i (shiftPins x B) (fun σ => U.value σ x / (d.val : ℝ)))| ≤
        ∑ x : Torus d L, |expect p i (shiftPins x B) (fun σ => f σ x) -
          expect p i (shiftPins x B) (fun σ => U.value σ x / (d.val : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ x : Torus d L, |expect p i (shiftPins x B) (fun σ => f σ x) -
          expect p i (shiftPins x B) (fun σ => U.value σ x / (d.val : ℝ))| ≤
        ∑ _x : Torus d L, a :=
      Finset.sum_le_sum fun x _ => hpt x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    exact h1.trans h2
  have hfinal : |tayAverage p i B f -
      tayAverage p i B (fun σ x => U.value σ x / (d.val : ℝ))| ≤ a := by
    rw [hdiff, abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
    exact hsum.trans_eq (mul_comm _ _)

  have hgfirst : First q (fun σ => U.value σ 0 / (d.val : ℝ)) := first_div (hUF 0) _
  have hstat : tayAverage p i B (fun σ x => U.value σ x / (d.val : ℝ)) =
      expect p i B (fun σ => U.value σ 0 / (d.val : ℝ)) :=
    hSt i B q (fun σ x => U.value σ x / (d.val : ℝ)) hgfirst (moves_scale U _)
  have hexp : expect p i B (fun σ => U.value σ 0 / (d.val : ℝ)) =
      expect p i B (fun σ => U.value σ 0) / (d.val : ℝ) :=
    expect_div p i B _ _
  rw [hexp] at hstat
  rw [← hstat]
  exact hfinal

end Parisi.TaylorExpansion.Proofs
