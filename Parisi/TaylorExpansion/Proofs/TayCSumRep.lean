module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private theorem tayRep_sum_aux {d : Dim} {L : Side} (hF : tayForms d L)
    (n v R : ℕ) (c : ℝ) (D : Finset (Torus d L)) (g : Torus d L → Field d L)
    (hc : ∀ h ∈ D, tayRep n v R c (g h)) :
    tayRep n v R ((D.card : ℝ) * c) (fun σ x => ∑ h ∈ D, g h σ x) := by
  obtain ⟨hW, -, hZero, hAdd, -, -, -, -, -⟩ := hF
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty]
    exact hW n 0 0 n v R 0 0 _ (hZero n) le_rfl (Nat.zero_le v) (Nat.zero_le R) le_rfl
  | @insert j s hj ih =>
    have h1 : tayRep n v R c (g j) := hc j (Finset.mem_insert_self j s)
    have h2 := ih (fun h hh => hc h (Finset.mem_insert_of_mem hh))
    have h3 := hAdd n v R c ((s.card : ℝ) * c) (g j) (fun σ x => ∑ h ∈ s, g h σ x) h1 h2
    have hcard : ((insert j s).card : ℝ) * c = c + (s.card : ℝ) * c := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hfun : (fun σ x => ∑ h ∈ insert j s, g h σ x) =
        fun σ x => g j σ x + ∑ h ∈ s, g h σ x := by
      funext σ x
      rw [Finset.sum_insert hj]
    rw [hcard, hfun]
    exact h3

public theorem TayCSumRep : Parisi.TayCSumRepStatement := by
  intro d L hF n v R a t D g hyp
  have hSc := hF.2.2.2.2.2.1
  have hU := tayRep_sum_aux hF n v R (a / (d.val : ℝ) * t) D g hyp
  have hd : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr (PNat.pos d)
  have hd0 : (d.val : ℝ) ≠ 0 := ne_of_gt hd
  have hS := hSc n v R _ (d.val : ℝ) _ hU
  have key : |(d.val : ℝ)| * ((D.card : ℝ) * (a / (d.val : ℝ) * t)) =
      (D.card : ℝ) * (a * t) := by
    rw [abs_of_pos hd]
    field_simp
  rw [key] at hS
  exact hS

end Parisi.TaylorExpansion.Proofs
