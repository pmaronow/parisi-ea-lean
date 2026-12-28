module
public import Parisi.Permutations.Statements.Swap

namespace Parisi.Permutations.Proofs

public theorem PermSwapSupport : Parisi.PermSwapSupportStatement := by
  intro V _ K Q x y hK hQ
  unfold Parisi.ValidProfile at hK
  obtain ⟨hKs, _, hKd⟩ := hK
  dsimp only
  refine ⟨fun i j => ?_, ?_, ?_, ?_, fun i j hi1 hi2 hj1 hj2 => ?_⟩
  · unfold Parisi.permSlope Parisi.permRelabel
    rw [hKs (Equiv.swap x y i) (Equiv.swap x y j), hKs i j, hQ i j]
  · simp [Parisi.permSlope, Parisi.permRelabel, hKd]
  · simp [Parisi.permSlope, Parisi.permRelabel, hKd]
  · simp [Parisi.permSlope, Parisi.permRelabel, hKs y x]
  · simp [Parisi.permSlope, Parisi.permRelabel, Equiv.swap_apply_of_ne_of_ne hi1 hi2,
      Equiv.swap_apply_of_ne_of_ne hj1 hj2]

end Parisi.Permutations.Proofs
