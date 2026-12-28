module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

private theorem torusK_apply (d : Dim) (L : Side) (x y : Torus d L) :
    torusK d L x y = if torusDist x y = 1 then (2 * (d.val : ℝ))⁻¹ else 0 := rfl

private theorem geom_fields {d : Dim} {L : Side} (hG : Parisi.Contracts.GeometryStatement) :
    (∀ x y : Torus d L, torusDist x y = torusDist y x) ∧
    (∀ x : Torus d L, torusDist x x = 0) ∧
    (∀ x y z : Torus d L, torusDist (x + z) (y + z) = torusDist x y) := by
  obtain ⟨_, _, hL⟩ := hG d
  obtain ⟨hgd, _, _, _, htr, _⟩ := hL L
  obtain ⟨hzero, hsymm, _⟩ := hgd
  exact ⟨fun x y => hsymm x y, fun x => (hzero x x).2 rfl, htr⟩

private theorem torusDist_reflect {d : Dim} {L : Side}
    (hsymm : ∀ x y : Torus d L, torusDist x y = torusDist y x)
    (htr : ∀ x y z : Torus d L, torusDist (x + z) (y + z) = torusDist x y)
    (x y a : Torus d L) : torusDist (a - x) (a - y) = torusDist x y := by
  have e1 : (a - x) + (x + y - a) = y := by abel
  have e2 : (a - y) + (x + y - a) = x := by abel
  calc torusDist (a - x) (a - y)
      = torusDist ((a - x) + (x + y - a)) ((a - y) + (x + y - a)) :=
        (htr (a - x) (a - y) (x + y - a)).symm
    _ = torusDist y x := by rw [e1, e2]
    _ = torusDist x y := hsymm y x

public theorem LCKernelStep : Parisi.LCKernelStepStatement := by
  intro hG d L
  dsimp only
  obtain ⟨hsymm, hdiag, htr⟩ := geom_fields (d := d) (L := L) hG
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y
    rw [torusK_apply, torusK_apply, hsymm x y]
  · intro x y
    rw [torusK_apply]
    split_ifs <;> positivity
  · intro x
    rw [torusK_apply, hdiag x]
    simp
  · intro x y z
    rw [torusK_apply, torusK_apply, htr x y z]
  · intro x y a
    rw [torusK_apply, torusK_apply, torusDist_reflect hsymm htr x y a]

public theorem _root_.Parisi.LCKernelStep : Parisi.LCKernelStepStatement :=
  Parisi.LocalChain.Proofs.LCKernelStep

end Parisi.LocalChain.Proofs
