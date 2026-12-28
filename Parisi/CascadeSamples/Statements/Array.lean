module
public import Parisi.CascadeSamples.Statements.Sampling
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.CascadeFreshMoments

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
namespace Parisi.CascadeSamples

variable {r : ℕ}

def extendB (m : Fin r → ℝ) (k : ℕ) : ℝ :=
  if h : k < r then m ⟨k, h⟩ else 0

def point (q : Fin (r+1) → UnitQ) (k : ℕ) : UnitQ :=
  q ⟨min k r, Nat.lt_succ_of_le (min_le_right k r)⟩

def height (q : Fin (r+1) → UnitQ) (k : ℕ) : ℝ := (point q k).val

def patch (q : Fin (r+1) → UnitQ) (σ : Draws r) : RealArray :=
  diagonalPatch 1 (cascadeScalarArray r (height q) σ)

def realEntries (R : Arr) : RealArray := fun i j => (R i j).val

def ExponentsStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    truncateB r (extendB m) = m ∧ CascadeExponents r (extendB m)

def PrefixStatement : Prop :=
  ∀ (r : ℕ) (v w : LabeledLeaf r) (i : Fin r),
    child ((label r).symm v) i = child ((label r).symm w) i ↔
      i.val + 1 ≤ labeledCommonDepth r v w

def DepthStatement : Prop :=
  ∀ (r : ℕ) (q : Fin (r+1) → UnitQ) (α β : Branches r) (d : ℕ), d ≤ r →
    (∀ i : Fin r, child α i = child β i ↔ i.val + 1 ≤ d) →
    depthValue q α β = height q d

def PatchStatement : Prop :=
  ∀ (r : ℕ) (q : Fin (r+1) → UnitQ) (σ : Draws r),
    realEntries (readArray q σ) = patch q σ

def PatchGramStatement : Prop :=
  ∀ (r : ℕ) (q : Fin (r+1) → UnitQ), StrictMono q →
    ∀ σ : Draws r, GramDiagonal 1 (patch q σ)

def GramTransferStatement : Prop :=
  ∀ R : Arr, GramDiagonal 1 (realEntries R) → Gram R ∧ ∀ i, (R i i).val = 1

def SupportedStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), Measurable (readArray q) →
    (∀ σ, Gram (readArray q σ) ∧ ∀ i, (readArray q σ i i).val = 1) →
    ∀ᵐ R ∂(drawLaw r b q).toMeasure, Gram R ∧ ∀ i, (R i i).val = 1

def ExchangeStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), Measurable (readArray q) →
    ∀ e : Equiv.Perm ℕ, (drawLaw r b q).map (fun R i j => R (e i) (e j)) = drawLaw r b q

def GeometryStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), StrictMono q →
    Measurable (readArray q) → GramLaw (drawLaw r b q) ∧
    ∀ᵐ R ∂(drawLaw r b q).toMeasure, ∀ i, (R i i).val = 1

def EventStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), CascadeExponents r b →
    HasGhirlandaGuerra (realEntries ∘ readArray q) (cascadeReplicaLaw r b)

def EraseStatement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (g : ℕ → ℝ),
    (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), g i.val) =
      ∑ i ∈ Finset.Ico 1 n, g i

def ResidualStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), CascadeExponents r b →
    (∀ σ, realEntries (readArray q σ) = patch q σ) →
    ∀ (n : ℕ) (hn : 2 ≤ n) (F : C(Block 1 n, ℝ)) (f : C(Signed, ℝ)),
    let μ := cascadeReplicaLaw r b
    let X := fun σ => F (block n (readArray q σ))
    let y := fun i σ => f (readArray q σ 0 i)
    (n : ℝ) * (∫ σ, X σ * y n σ ∂μ) - (∫ σ, X σ ∂μ) * (∫ σ, y 1 σ ∂μ) -
      (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), ∫ σ, X σ * y i.val σ ∂μ) = 0

def EvaluationStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), Measurable (readArray q) →
    ∀ g : Arr → ℝ, Continuous g →
    Integrable g (drawLaw r b q).toMeasure ∧
    Integrable (fun σ => g (readArray q σ)) (cascadeReplicaLaw r b) ∧
    (∫ R, g R ∂(drawLaw r b q).toMeasure) =
      ∫ σ, g (readArray q σ) ∂cascadeReplicaLaw r b

def IdentityStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), CascadeExponents r b →
    Measurable (readArray q) → GG (drawLaw r b q)

end Parisi.CascadeSamples
