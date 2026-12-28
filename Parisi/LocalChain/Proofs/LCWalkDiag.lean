module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

private theorem lcMass_nonneg {d : Dim} {L : Side} (F : Parisi.Spatial.Form d L) :
    0 ≤ F.mass := by
  unfold Parisi.Spatial.Form.mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  exact abs_nonneg _

private theorem lcValid_mono {d : Dim} {L : Side} {F : Parisi.Spatial.Form d L}
    {n R S : ℕ} (h : F.Valid n R) (hRS : R ≤ S) : F.Valid n S := by
  unfold Parisi.Spatial.Form.Valid at h ⊢
  intro a ha
  obtain ⟨h1, h2, h3, h4⟩ := h a ha
  exact ⟨h1, h2, h3, fun x hx => (h4 x hx).trans hRS⟩

private theorem lcLen_mult {d : Dim} {L : Side} (C : Parisi.Spatial.Form d L)
    (J : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.len (Parisi.Spatial.Factor.mult C :: J) = Parisi.Spatial.len J := by
  simp [Parisi.Spatial.len]

private theorem lcWidth_mult {d : Dim} {L : Side} (C : Parisi.Spatial.Form d L)
    (J : Parisi.Spatial.Chain d L) :
    Parisi.Spatial.chainWidth (Parisi.Spatial.Factor.mult C :: J) =
      C.width + Parisi.Spatial.chainWidth J := by
  simp [Parisi.Spatial.chainWidth, Parisi.Spatial.factorWidth]

private theorem lcWalk_mult {d : Dim} {L : Side} (C : Parisi.Spatial.Form d L)
    (J : Parisi.Spatial.Chain d L) (b : Torus d L) :
    Parisi.lcWalk (Parisi.Spatial.Factor.mult C :: J) b =
      Parisi.lcTimes C (Parisi.lcWalk J b) := rfl

public theorem LCWalkDiag : Parisi.LCWalkDiagStatement := by
  unfold Parisi.LCWalkDiagStatement
  intro hDiag hSites hSums d L C J n R hC hJ
  obtain ⟨hCV, hCM⟩ : C.Valid n R ∧ C.mass ≤ 1 := hC
  unfold Parisi.LCWalkData at hJ ⊢
  intro b
  dsimp only
  obtain ⟨hV, hM, hWd, hVal⟩ := hJ b
  rw [lcWalk_mult, lcLen_mult, lcWidth_mult]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hSites C (Parisi.lcWalk J b) n (Parisi.Spatial.len J + R)
      (lcValid_mono hCV (Nat.le_add_left R _)) hV
  · rw [(hSums C (Parisi.lcWalk J b)).1]
    exact (mul_le_of_le_one_left (lcMass_nonneg _) hCM).trans hM
  · show C.width + (Parisi.lcWalk J b).width = _
    rw [hWd]
  · intro σ x
    rw [(hSums C (Parisi.lcWalk J b)).2 σ x, hVal σ x]
    exact (hDiag (C.value σ) (Parisi.Spatial.matrix J σ true) x (x + b)).symm

public theorem _root_.Parisi.LCWalkDiag : Parisi.LCWalkDiagStatement :=
  Parisi.LocalChain.Proofs.LCWalkDiag

end Parisi.LocalChain.Proofs
