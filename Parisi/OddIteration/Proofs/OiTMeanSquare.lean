module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open Parisi

private theorem first_sum {d : Dim} {L : Side} {n : ℕ} {ι : Type} (s : Finset ι)
    (F : ι → Parisi.Spatial.Test d L) (h : ∀ x, Parisi.Spatial.First n (F x)) :
    Parisi.Spatial.First n (fun σ => ∑ x ∈ s, F x σ) := by
  intro σ τ hστ
  exact Finset.sum_congr rfl fun x _ => h x σ τ hστ

private theorem first_sq {d : Dim} {L : Side} {n : ℕ} {Z : Parisi.Spatial.Field d L}
    (h : Parisi.Spatial.FieldFirst n Z) (x : Torus d L) :
    Parisi.Spatial.First n (fun σ => Z σ x ^ 2) := by
  intro σ τ hστ
  have e : Z σ x = Z τ x := h x σ τ hστ
  show Z σ x ^ 2 = Z τ x ^ 2
  rw [e]

private theorem expect_sum {d : Dim} {L : Side}
    (hLin : Parisi.oiExpectLinStatement) (hConst : Parisi.oiExpectConstStatement)
    (p : Parisi.Parameters) (hp : Parisi.Spatial.auxFacts p d L)
    (i : Parisi.Spatial.System) (n : ℕ) (F : Torus d L → Parisi.Spatial.Test d L)
    (hF : ∀ x, Parisi.Spatial.First n (F x)) (s : Finset (Torus d L)) :
    Parisi.Spatial.expect p i ∅ (fun σ => ∑ x ∈ s, F x σ)
      = ∑ x ∈ s, Parisi.Spatial.expect p i ∅ (F x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h0 := hConst p d L hp i ∅ 0
    simp only [Finset.sum_empty]
    exact h0
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    have hl := hLin p d L hp i ∅ n (F a) (fun σ => ∑ x ∈ s, F x σ) 1 (hF a)
      (first_sum s F hF)
    simp only [one_mul] at hl
    rw [hl, ih]

public theorem OiTMeanSquare : Parisi.oiTMeanSquareStatement := by
  unfold Parisi.oiTMeanSquareStatement
  intro hLin hDom hConst p d L hp i n Z M hZ hbound
  classical
  have hsq : ∀ x : Torus d L, Parisi.Spatial.First n (fun σ => Z σ x ^ 2) :=
    fun x => first_sq hZ x
  have hsum : Parisi.Spatial.First n (fun σ => ∑ x, Z σ x ^ 2) :=
    first_sum Finset.univ (fun x σ => Z σ x ^ 2) hsq
  have key : Parisi.Spatial.expect p i ∅ (fun σ => ∑ x, Z σ x ^ 2)
      = ∑ x, Parisi.Spatial.expect p i ∅ (fun σ => Z σ x ^ 2) :=
    expect_sum hLin hConst p hp i n (fun x σ => Z σ x ^ 2) hsq Finset.univ
  have hcard : (0 : ℝ) < (Fintype.card (Torus d L) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hbd : ∀ σ, |∑ x, Z σ x ^ 2| ≤ M ^ 2 * (Fintype.card (Torus d L) : ℝ) := by
    intro σ
    have hnn : 0 ≤ ∑ x, Z σ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    rw [abs_of_nonneg hnn]
    exact hbound σ
  have hconstF : Parisi.Spatial.First n
      (fun _ : Parisi.Spatial.Config d L => M ^ 2 * (Fintype.card (Torus d L) : ℝ)) :=
    fun σ τ _ => rfl
  have hup : Parisi.Spatial.expect p i ∅ (fun σ => ∑ x, Z σ x ^ 2)
      ≤ M ^ 2 * (Fintype.card (Torus d L) : ℝ) := by
    have h1 := hDom p d L hp i ∅ n (fun σ => ∑ x, Z σ x ^ 2)
      (fun _ => M ^ 2 * (Fintype.card (Torus d L) : ℝ)) hsum hconstF hbd
    rw [hConst p d L hp i ∅ (M ^ 2 * (Fintype.card (Torus d L) : ℝ))] at h1
    exact le_trans (le_abs_self _) h1
  unfold Parisi.Spatial.normSq Parisi.mean
  rw [div_le_iff₀ hcard, ← key]
  exact hup

end Parisi.OddIteration.Proofs
