module
public import Parisi.PinProducts.Statements.Base

@[expose] public section
noncomputable section
open scoped Classical
namespace Parisi
open Spatial

def PPEAmplitudeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    ∀ c ∈ incident B, amplitudes p (torusK d L) c = Real.sqrt (PP.v p d)

end Parisi
