module
public import Parisi.GibbsSpecification.Statements.Finite

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace Parisi

variable {d : Dim} {V : Type} [AddCommGroup V]

def gsPick (e : Axis d → V) (h : gsDirections e) (a : V × Option (Axis d)) :
    SpinGlass.Bond V ⊕ V :=
  match a.2 with
  | none => .inr a.1
  | some i => .inl (gsBond e h a.1 i)

def gsScale (p : Parameters) (d : Dim) (j : Option (Axis d)) (u : ℝ) : ℝ :=
  match j with
  | none => u
  | some _ => u / coupling p d

def gsColumn (p : Parameters) (e : Axis d → V) (a : SpinGlass.Bond V ⊕ V) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (match a with
    | .inl b => p.t * gsK e (b.val.out.2 - b.val.out.1)
    | .inr _ => p.γ))

def gsPublicColumn (p : Parameters) (d : Dim) (j : Option (Axis d)) : Measure ℝ :=
  gaussianReal 0 (match j with
    | none => p.γ.toNNReal
    | some _ => 1)

def GSIndexStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V)
    (h : gsDirections e),
    Function.Injective (gsPick e h) ∧ ∀ w x j,
      gsRead p e w x j = gsScale p d j (w (gsPick e h (x,j)))

def GSVarianceStatement : Prop :=
  GSDisplacementStatement →
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V)
    (b : SpinGlass.Bond V),
    gsColumn p e (.inl b) = if b.val ∈ range (gsPair e) then
      gaussianReal 0 (p.t / (2 * d.val)).toNNReal else Measure.dirac 0

def GSRescaleStatement : Prop :=
  GSDisplacementStatement → GSVarianceStatement →
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V)
    (h : gsDirections e) (a : V × Option (Axis d)),
    (gsColumn p e (gsPick e h a)).map (gsScale p d a.2) = gsPublicColumn p d a.2

def GSProductStatement : Prop :=
  GSIndexStatement → GSDisplacementStatement → GSVarianceStatement → GSRescaleStatement →
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V),
    gsDirections e → (SpinGlass.disorderLaw (gsK e) p.t p.γ).map (gsRead p e) =
      (disorder p d V).toMeasure

def GSSparseStatement : Prop :=
  GSDisplacementStatement → GSVarianceStatement →
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] [Countable V] (e : Axis d → V),
    ∀ᵐ w ∂SpinGlass.disorderLaw (gsK e) p.t p.γ, gsSparse e w

def GSGaussianStatement : Prop :=
  (∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] (e : Axis d → V),
    gsDirections e → (SpinGlass.disorderLaw (gsK e) p.t p.γ).map (gsRead p e) =
      (disorder p d V).toMeasure) ∧
  ∀ (p : Parameters) (d : Dim) (V : Type) [AddCommGroup V] [Countable V] (e : Axis d → V),
    ∀ᵐ w ∂SpinGlass.disorderLaw (gsK e) p.t p.γ, gsSparse e w

def GSProjectedPairStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ) (hn : 0 < n)
    (w : SpinGlass.Disorder (SpinGlass.Torus d.val n)), gsSparse (gsTorusStep d n) w →
    gsProject p d (SpinGlass.repeatDisorder w, SpinGlass.repeatedGibbs w) =
      gsRepeat p (gsSide n hn) (gsRead p (gsTorusStep d n) w)

def GSProjectedLawStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (n : ℕ) (hn : 0 < n),
    (SpinGlass.torusJointLaw (gsKs d n) p.t p.γ).map (gsProject p d) =
      (periodicLaw p d (gsSide n hn)).toMeasure

def GSProjectionStatement : Prop :=
  GSGaussianStatement ∧ GSProjectedLawStatement

end Parisi
