module
public import Parisi.CascadeSamples.Statements.Array

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
namespace Parisi.CascadeSamples

variable {r : ℕ}

def values (q : Fin (r+1) → UnitQ) (f : C(Signed, ℝ)) (d : ℕ) : ℝ :=
  f (embed (point q d))

def tailSum (r : ℕ) (b a : ℕ → ℝ) : ℝ :=
  a 0 + ∑ i : Fin r, (a (i.val+1) - a i.val) * (1 - b i.val)

def steps (q : Fin (r+1) → UnitQ) (a : ℕ → ℝ) (x : UnitQ) : ℝ :=
  a 0 + ∑ i : Fin r, (a (i.val+1) - a i.val) *
    (Set.Iic (q i.castSucc))ᶜ.indicator (fun _ => (1 : ℝ)) x

def GridValueStatement : Prop :=
  ∀ (r : ℕ) (q : Fin (r+1) → UnitQ), StrictMono q →
    ∀ (f : C(Signed, ℝ)) (k : Fin (r+1)),
      steps q (values q f) (q k) = f (embed (q k))

def TailIntegralStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ) (a : ℕ → ℝ),
    Integrable (steps q a) ν.toMeasure ∧
    (∫ x, steps q a x ∂ν.toMeasure) = tailSum r (extendB (levels ν q)) a

def AtomicTestStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
    ∀ f : C(Signed, ℝ), Integrable (fun x => f (embed x)) ν.toMeasure ∧
    (∫ x, f (embed x) ∂ν.toMeasure) = tailSum r (extendB (levels ν q)) (values q f)

def PairTestStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), CascadeExponents r b →
    (∀ σ, realEntries (readArray q σ) = patch q σ) →
    ∀ f : C(Signed, ℝ),
    (∫ σ, f (readArray q σ 0 1) ∂cascadeReplicaLaw r b) = tailSum r b (values q f)

def SignedLawStatement : Prop :=
  ∀ (P : Law Arr) (ν : OrderLaw),
    (∀ f : C(Signed, ℝ),
      (∫ R, f (R 0 1) ∂P.toMeasure) = ∫ x, f (embed x) ∂ν.toMeasure) →
    P.map (fun R => R 0 1) = onSigned ν

def MarginalStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
    CascadeExponents r (extendB (levels ν q)) → Measurable (readArray q) →
    (drawLaw r (extendB (levels ν q)) q).map (fun R => R 0 1) = onSigned ν

end Parisi.CascadeSamples
