module
public import Parisi.OddExpansion.Statements.Budgets

namespace Parisi.OddExpansion.Proofs

private lemma oeZero_pack (C : ℝ) (d : Parisi.Dim) (L : Parisi.Side)
    (N : Parisi.Spatial.Node d L) (r : Parisi.Torus d L) (m n v R : ℕ) :
    Parisi.oePack C 0 (Parisi.oeZero d L) N r m n v R := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Parisi.oeGrow, Parisi.oeZero, Parisi.Spatial.mass]
  · simp [Parisi.oeShort, Parisi.oeZero, Parisi.Spatial.mass]
  · intro a ha
    simp [Parisi.oeZero] at ha

private lemma oeZero_extra (C : ℝ) (d : Parisi.Dim) (L : Parisi.Side)
    (N : Parisi.Spatial.Node d L) (r : Parisi.Torus d L) (m n v R b : ℕ) :
    Parisi.oeExtra C 0 (Parisi.oeZero d L) N r m n v R b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp [Parisi.oeZero] at ha
  · intro a ha
    simp [Parisi.oeZero] at ha
  · simp [Parisi.oeZero, Parisi.Spatial.mass]
  · simp [Parisi.oeZero, Parisi.Spatial.Form.Valid]
  · simp [Parisi.oeZero]
  · simp [Parisi.oeZero, Parisi.Spatial.Form.mass]

private lemma oeZero_regular (d : Parisi.Dim) (L : Parisi.Side) (p : Parisi.Parameters)
    (i : Parisi.Spatial.System) (F : Parisi.Spatial.Field d L) :
    (Parisi.oeZero d L).regular p i F = 0 := by
  unfold Parisi.Spatial.Expansion.regular
  simp [Parisi.oeZero, Parisi.Spatial.evalList]

private lemma oeZero_pinnedAt (d : Parisi.Dim) (L : Parisi.Side) (p : Parisi.Parameters)
    (i : Parisi.Spatial.System) (B : Finset (Parisi.Torus d L)) (F : Parisi.Spatial.Form d L) :
    (Parisi.oeZero d L).pinnedAt p i B F = 0 := by
  have hz : ∀ σ x, (Parisi.oeZero d L).correction.value σ x = 0 := by
    intro σ x
    simp [Parisi.oeZero, Parisi.Spatial.Form.value]
  have he : Parisi.Spatial.expect p i B
      (fun σ => (Parisi.oeZero d L).correction.value σ 0) = 0 := by
    simp only [hz]
    unfold Parisi.Spatial.expect Parisi.Spatial.markedAverage
    simp
  unfold Parisi.Spatial.Expansion.pinnedAt
  rw [he]
  simp [Parisi.oeZero, Parisi.Spatial.evalList]

public theorem oeEmpty : Parisi.oeEmptyStatement := by
  unfold Parisi.oeEmptyStatement
  intro d L C N r m n v R b
  refine ⟨oeZero_pack C d L N r m n v R, oeZero_extra C d L N r m n v R b, ?_, ?_⟩
  · intro p i F
    exact oeZero_regular d L p i F
  · intro p i B F
    exact oeZero_pinnedAt d L p i B F

end Parisi.OddExpansion.Proofs
