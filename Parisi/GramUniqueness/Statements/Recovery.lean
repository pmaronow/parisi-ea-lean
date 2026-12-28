module
public import Parisi.Model.Public

@[expose] public section
noncomputable section

namespace Parisi.GramUniqueness

def coordinates (s : Finset (ℕ × ℕ)) (R : Arr) : s → Signed :=
  fun a => R a.val.1 a.val.2

def CoordinateFactorStatement : Prop :=
  ∀ s : Finset (ℕ × ℕ), ∃ (n : ℕ) (π : Block 1 n → s → Signed),
    Measurable π ∧ coordinates s = π ∘ block n

def FiniteLawsDetermineStatement : Prop :=
  ∀ P Q : Law Arr,
    (∀ s : Finset (ℕ × ℕ),
      P.toMeasure.map (coordinates s) = Q.toMeasure.map (coordinates s)) → P = Q

def BlocksDetermineStatement : Prop :=
  ∀ P Q : Law Arr,
    (∀ n : ℕ, P.toMeasure.map (block n) = Q.toMeasure.map (block n)) → P = Q

end Parisi.GramUniqueness
