module
public import Parisi.Heat.Statements.Product

@[expose] public section
noncomputable section
open Set
namespace Parisi.Heat

def mix {I : Type} (v w : I → ℝ) (s : ℝ) (i : I) : ℝ :=
  (1 - s) * v i + s * w i

def AffineStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I]
    (F : (I → ℝ) → ℝ) (P : (I → ℝ) → I → ℝ),
    (∀ q : I → ℝ, (∀ i, 0 ≤ q i) → ∀ i,
      HasDerivWithinAt (fun x => F (Function.update q i x)) (P q i) (Ici 0) (q i)) →
    (∀ i, Continuous (fun q => P q i)) →
    ∀ (v w : I → ℝ), (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ w i) → ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => F (mix v w y))
        (∑ i, (w i - v i) * P (mix v w s) i) (Icc 0 1) s

end Parisi.Heat
