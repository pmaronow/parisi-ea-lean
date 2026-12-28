module
public import Parisi.LocalChain.Statements.Offset

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem lcSelectSingle {d : Dim} {L : Side} (s x b : Torus d L)
    (σ : Config d L) :
    matrix [Factor.conv s] σ true x (x + b) = convolve s true x (x + b) := by
  simp [matrix, factorValue, mul, identity]

private theorem lcTranslateEntry {d : Dim} {L : Side} (s b x : Torus d L)
    (hT : LCConvolutionStatement) :
    convolve s true x (x + b) = convolve s true 0 b := by
  have h := hT (d := d) (L := L) s true (fun h => absurd h (by decide))
  have h2 := h.2.1 0 b x
  rw [zero_add, add_comm b x] at h2
  exact h2

public theorem LCZeroWidthStep : Parisi.LCZeroWidthStepStatement := by
  intro hC hN hT d L s b n
  dsimp only
  obtain ⟨hValid, hmass, hval⟩ := hC d L (convolve s true 0 b) n 0
  refine ⟨rfl, hValid, ?_, ?_⟩
  · rw [hmass]
    exact ((hN s).2 b).1
  · intro σ x
    rw [hval σ x, lcSelectSingle, lcTranslateEntry s b x hT]

public theorem _root_.Parisi.LCZeroWidthStep : Parisi.LCZeroWidthStepStatement :=
  Parisi.LocalChain.Proofs.LCZeroWidthStep

end Parisi.LocalChain.Proofs
