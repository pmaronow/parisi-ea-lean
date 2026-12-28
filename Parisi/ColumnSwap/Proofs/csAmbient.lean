module
public import Parisi.ColumnSwap.Statements.Laws

namespace Parisi.ColumnSwap.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

private theorem average_const_one {d : Dim} {L : Side} (p : Parameters) :
    average (finite p d L) (fun _ => (1 : ℝ)) = 1 := by
  unfold average
  simp

private theorem first_zero_one {d : Dim} {L : Side} :
    First 0 (fun _ : Config d L => (1 : ℝ)) :=
  fun _ _ _ => rfl

private theorem expect_const_one {d : Dim} {L : Side} (p : Parameters) :
    expect p System.original (∅ : Finset (Torus d L)) (fun _ => (1 : ℝ)) =
      (ambient d L).real Set.univ := by
  unfold expect markedAverage
  simp

private theorem ambient_univ_eq_one {d : Dim} {L : Side}
    (h : (ambient d L).real Set.univ = 1) : ambient d L Set.univ = 1 := by
  have htop : ambient d L Set.univ ≠ ⊤ := by
    intro htop
    rw [measureReal_def, htop, ENNReal.toReal_top] at h
    norm_num at h
  rw [measureReal_def] at h
  rw [← ENNReal.ofReal_toReal htop, h, ENNReal.ofReal_one]

public theorem csAmbient : Parisi.csAmbientStatement := by
  unfold Parisi.csAmbientStatement
  intro p d L haux
  unfold Parisi.Spatial.auxFacts at haux
  obtain ⟨-, -, -, -, -, -, hid, -⟩ := haux
  have h0 := hid 0 (fun _ => (1 : ℝ)) first_zero_one
  have hreal : (ambient d L).real Set.univ = 1 := by
    rw [← expect_const_one p, h0, average_const_one p]
  exact ⟨ambient_univ_eq_one hreal⟩

end Parisi.ColumnSwap.Proofs
