module
public import Parisi.OddIteration.Statements.Collect

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private lemma oiEmpty_witness (d : Dim) (L : Side) (F : Form d L) (r : Torus d L)
    (m n v R : ℕ) : oiWitness F r m n v R 0 (oiEmpty d L) := by
  simp [oiWitness, oiGood, oiEmpty, Form.Valid, mass, Form.mass]

private lemma oiEmpty_correction_value (d : Dim) (L : Side) (σ : Config d L) (x : Torus d L) :
    (oiEmpty d L).correction.value σ x = 0 := by
  simp [oiEmpty, Form.value]

private lemma oiEmpty_expect_zero (p : Parameters) (d : Dim) (L : Side) (i : System)
    (B : Finset (Torus d L)) :
    Parisi.Spatial.expect p i B (fun _ => (0 : ℝ)) = 0 := by
  unfold Parisi.Spatial.expect Parisi.Spatial.markedAverage
  simp

private lemma oiEmpty_pinnedAt (p : Parameters) (d : Dim) (L : Side) (i : System)
    (B : Finset (Torus d L)) (F : Form d L) :
    (oiEmpty d L).pinnedAt p i B F = 0 := by
  have hzero : (fun σ : Config d L => (oiEmpty d L).correction.value σ 0) = fun _ => (0 : ℝ) := by
    funext σ
    exact oiEmpty_correction_value d L σ 0
  unfold Expansion.pinnedAt
  rw [hzero, oiEmpty_expect_zero]
  simp [oiEmpty, evalList]

public theorem OiEmpty : Parisi.oiEmptyStatement := by
  unfold Parisi.oiEmptyStatement
  intro d L F r m n v R
  exact ⟨oiEmpty_witness d L F r m n v R, fun p i B => oiEmpty_pinnedAt p d L i B F⟩

end Parisi.OddIteration.Proofs
