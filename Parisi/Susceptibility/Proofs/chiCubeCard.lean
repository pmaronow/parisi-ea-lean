module
public import Parisi.Susceptibility.Statements.Cube

namespace Parisi.Susceptibility.Proofs

private theorem chiInterval_card (r : ℕ) :
    (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
  rw [Int.card_Icc]
  have h : (r : ℤ) + 1 - -(r : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h, Int.toNat_natCast]

private theorem chiZero_mem (d : Dim) (r : ℕ) :
    (0 : Lattice d) ∈
      Fintype.piFinset fun _ : Axis d => Finset.Icc (-(r : ℤ)) (r : ℤ) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [Pi.zero_apply, Finset.mem_Icc]
  constructor <;> omega

public theorem chiCubeCard : Parisi.chiCubeCardStatement := by
  unfold Parisi.chiCubeCardStatement
  intro d r
  unfold Parisi.chiPuncturedCube
  rw [Finset.card_erase_of_mem (chiZero_mem d r), Fintype.card_piFinset]
  simp only [chiInterval_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Parisi.Susceptibility.Proofs
