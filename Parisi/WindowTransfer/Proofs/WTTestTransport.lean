module
public import Parisi.WindowTransfer.Statements.Criterion

open MeasureTheory Filter Topology

namespace Parisi.WindowTransfer.Proofs

public theorem WTTestTransport : Parisi.WTTestTransportStatement := by
  unfold Parisi.WTTestTransportStatement
  intro k _ _ P A Λ μ H1 H2
  have key : ∀ (n : ℕ) (f : C(Fin k → Parisi.Block 1 n, ℝ)),
      Tendsto (fun d => ∫ R, f (fun j => Parisi.block n (R j)) ∂(μ d).toMeasure) atTop
        (𝓝 (∫ R, f (fun j => Parisi.block n (R j)) ∂(Parisi.diagLaw k Λ).toMeasure)) ↔
      Tendsto (fun d => Parisi.average (P d)
        (fun σ => f fun l => Parisi.block n (Parisi.window (A d l) σ)))
        atTop (𝓝 (∫ R, f (fun _ => Parisi.block n R) ∂Λ.toMeasure)) := by
    intro n f
    have h1 : (fun d => ∫ R, f (fun j => Parisi.block n (R j)) ∂(μ d).toMeasure) =
        (fun d => Parisi.average (P d)
          (fun σ => f fun l => Parisi.block n (Parisi.window (A d l) σ))) :=
      funext fun d => H1 d (Parisi.wtRead n (id : Fin k → Fin k) f)
    have h2 : (∫ R, f (fun j => Parisi.block n (R j)) ∂(Parisi.diagLaw k Λ).toMeasure) =
        ∫ R, f (fun _ => Parisi.block n R) ∂Λ.toMeasure :=
      H2 (Parisi.wtRead n (id : Fin k → Fin k) f)
    rw [h1, h2]
  unfold Parisi.TestBlocks
  constructor
  · intro h n f
    exact (key n f).1 (h n f)
  · intro h n f
    exact (key n f).2 (h n f)

end Parisi.WindowTransfer.Proofs
