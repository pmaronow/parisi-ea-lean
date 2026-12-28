module
public import Parisi.ExchangeScore.Statements.Tree

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Cascade Contracts

variable {d : Dim} {L : Side}

def xsLift (π : Equiv.Perm (Torus d L)) (ρ : Equiv.Perm (XsJ d L)) : Prop :=
  (∀ z, ρ (.inl z) = .inl (π z)) ∧
    ∀ e : Edge (Torus d L), ∃ e' : Edge (Torus d L),
      ρ (.inr e) = .inr e' ∧ e'.val = Sym2.map π e.val

def xsMarks (π : Equiv.Perm (Torus d L)) (z : Marks (depth d) (Vec d L)) :
    Marks (depth d) (Vec d L) := fun k b => z k b ∘ π

def xsTreeSwap (π : Equiv.Perm (Torus d L)) (τ : Tree d L) : Tree d L :=
  (τ.1, xsMarks π τ.2)

def xsEnvSwap (π : Equiv.Perm (Torus d L)) (ρ : Equiv.Perm (XsJ d L)) (ω : Env d L) :
    Env d L := (ω.1 ∘ ρ, xsTreeSwap π ω.2)

def XsLiftStatement : Prop :=
  ∀ (d : Dim) (L : Side) (π : Equiv.Perm (Torus d L)), ∃ ρ, xsLift π ρ

def XsIidStatement : Prop :=
  ∀ (I : Type) (π : Equiv.Perm I),
    MeasurePreserving (fun z : I → ℝ => z ∘ π) (iid I).toMeasure (iid I).toMeasure

def XsMarksStatement : Prop :=
  ∀ (d : Dim) (L : Side) (π : Equiv.Perm (Torus d L)),
    MeasurePreserving (fun z : Vec d L => z ∘ π) (iid (Torus d L)).toMeasure
      (iid (Torus d L)).toMeasure →
    let ν := (markLaw (r := depth d) (fun _ => iid (Torus d L))).toMeasure
    MeasurePreserving (xsMarks π) ν ν

def XsAmbientStatement : Prop :=
  ∀ (d : Dim) (L : Side) (π : Equiv.Perm (Torus d L)) (ρ : Equiv.Perm (XsJ d L)),
    MeasurePreserving (xsEnvSwap π ρ) (ambient d L) (ambient d L)

def XsEnergySwapStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (ρ : Equiv.Perm (XsJ d L)),
    xsLift (Equiv.swap x (x+s)) ρ →
    ∀ (p : Parameters) (z : XsY d L) (c : XsSpin d L),
      profileEnergy p (swappedProfile x s 1) (z ∘ ρ) c =
        profileEnergy p (torusK d L) z (c ∘ Equiv.swap x (x+s))

def XsOffsetSwapStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Torus d L) (i : System) (τ : Tree d L) (c : XsSpin d L),
    xsOffset i (xsTreeSwap (Equiv.swap x y) τ) c =
      xsOffset i τ (c ∘ Equiv.swap x y)

def xsHam (p : Parameters) (K : Mat d L) (i : System) (ω : Env d L) : XsH d L :=
  (auxSpin p K (amp d L i ∅)).hamiltonian ω

def xsConjugates (x y : Torus d L) (H' H : XsH d L) : Prop :=
  ∀ c, H' c = H (c ∘ Equiv.swap x y)

def XsHamiltonianStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (ρ : Equiv.Perm (XsJ d L)),
    xsLift (Equiv.swap x (x+s)) ρ →
    ∀ (p : Parameters) (i : System) (ω : Env d L),
      xsConjugates x (x+s)
        (xsHam p (swappedProfile x s 1) i (xsEnvSwap (Equiv.swap x (x+s)) ρ ω))
        (xsHam p (torusK d L) i ω)

def XsPinSwapStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (x y : Torus d L),
    x ∉ B → y ∉ B → ∀ H' H : XsH d L, xsConjugates x y H' H →
      ∀ c, xsQ B H' c = xsQ B H (c ∘ Equiv.swap x y)

def XsTupleSwapStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)), xsFormula B →
    ∀ (x y : Torus d L) (H' H : XsH d L),
      (∀ c, xsQ B H' c = xsQ B H (c ∘ Equiv.swap x y)) →
    ∀ (n : ℕ) (U : Test d L), First n U →
      xsMean (xsCond B H') U = xsMean (xsCond B H) (swapTest x y U)

def XsSampleSwapStatement : Prop :=
  SpinKernelStatement → ReplicasStatement →
    ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (B : Finset (Torus d L))
      (x s : Torus d L), x ∉ B → x+s ∉ B →
    ∀ ρ, xsLift (Equiv.swap x (x+s)) ρ →
    ∀ (n : ℕ) (U : Test d L), First n U → ∀ ω,
      xsSample p (swappedProfile x s 1) i B U (xsEnvSwap (Equiv.swap x (x+s)) ρ ω) =
        xsSample p (torusK d L) i B (swapTest x (x+s) U) ω

def XsEndpointStatement : Prop :=
  SpinKernelStatement → ReplicasStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (x s : Torus d L) (n : ℕ) (U : Test d L),
      First n U → x ∉ B → x+s ∉ B →
      along p i B x s U 1 = expect p i B (swapTest x (x+s) U)

def XsStartStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (x s : Torus d L) (U : Test d L), along p i B x s U 0 = expect p i B U

end Parisi
