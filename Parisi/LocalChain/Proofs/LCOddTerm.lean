module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

public theorem LCOddTerm : Parisi.LCOddTermStatement := by
  unfold Parisi.LCOddTermStatement
  intro d L n R w a r P c hB hrad hW
  obtain ⟨hU, hA, _, hR⟩ := hB
  unfold Parisi.LCOddBound Parisi.LCOddTermAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Parisi.Spatial.UnitTest
    intro σ
    exact hU (LCOddPull P σ)
  · unfold Parisi.Spatial.AtSites
    intro σ τ h
    exact hA (LCOddPull P σ) (LCOddPull P τ)
      (fun i hi x hx => h i hi (P x) (Finset.mem_image_of_mem P hx))
  · exact Finset.card_image_le
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rcases hW y with h | h
    · rw [h]
      have := hR y hy
      omega
    · rw [h]
      exact hrad y hy

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddTerm : Parisi.LCOddTermStatement :=
  Parisi.LocalChain.Proofs.LCOddTerm
