module
public import Parisi.PinProducts.Statements.Active

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical

namespace Parisi
open Spatial

namespace PP
variable {d : Dim} {L : Side}

def zeroPins (B : Finset (Torus d L)) (z : Noise (Torus d L)) : Noise (Torus d L) :=
  fun c => match c with
    | Sum.inl x => if x ∈ B then 0 else z c
    | Sum.inr _ => z c

def zeroH (p : Parameters) (i : System) (B : Finset (Torus d L)) (env : Env d L) :
    Spin (Torus d L) → ℝ :=
  (auxSpin p (torusK d L) (amp d L i B)).hamiltonian (zeroPins B env.1, env.2)

def negatives (B : Finset (Torus d L)) (σ : Spin (Torus d L)) : Finset (Torus d L) :=
  B.filter fun x => σ x = false

def atom (B : Finset (Torus d L)) (H : Spin (Torus d L) → ℝ) (σ : Spin (Torus d L)) : ℝ :=
  if σ ∈ pinEvent B then
    Real.exp (H σ) / (∑ ρ, if negatives B ρ = ∅ then Real.exp (H ρ) else 0)
  else 0

end PP

def PPNPatternStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ σ, PP.negatives B σ = ∅ ↔ σ ∈ pinEvent B) ∧
    ∀ A : Finset (Torus d L), A ⊆ B → ∀ F : Spin (Torus d L) → ℝ,
      (∑ σ, if PP.negatives B σ = A then F σ else 0) =
        ∑ σ, if σ ∈ pinEvent B then F (PP.force B A σ) else 0

def PPNEventWeightStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Spin (Torus d L) → ℝ) (E : Set (Spin (Torus d L))),
    (boltzmann H).toMeasure.real E =
      (∑ σ, if σ ∈ E then Real.exp (H σ) else 0) / partition H

def PPNConditionStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (H : Spin (Torus d L) → ℝ),
    (∀ σ, PP.negatives B σ = ∅ ↔ σ ∈ pinEvent B) →
    (∀ E : Set (Spin (Torus d L)), (boltzmann H).toMeasure.real E =
      (∑ σ, if σ ∈ E then Real.exp (H σ) else 0) / partition H) →
    ∀ σ, PP.mass (pinned (boltzmann H) B) σ = PP.atom B H σ

def PPNAtomShiftStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (H K : Spin (Torus d L) → ℝ),
    (∀ σ, PP.negatives B σ = ∅ ↔ σ ∈ pinEvent B) →
    (∃ c : ℝ, ∀ σ ∈ pinEvent B, H σ = K σ + c) →
    ∀ σ, PP.atom B H σ = PP.atom B K σ

def PPNZeroShiftStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (env : Env d L), ∃ c : ℝ, ∀ σ ∈ pinEvent B,
      (auxSpin p (torusK d L) (amp d L i B)).hamiltonian env σ = PP.zeroH p i B env σ + c

def PPNMassStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (env : Env d L) (σ : Spin (Torus d L)),
      PP.mass (PP.G p i B env) σ = PP.atom B (PP.zeroH p i B env) σ

def PPNLeafEvalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (σ : Spin (Torus d L)) (α : Leaves d),
    Measurable (fun τ : Tree d L => Real.exp (twist a (leafField τ α) σ))

def PPNExtraStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (σ : Spin (Torus d L)),
    (∀ α : Leaves d, Measurable (fun τ : Tree d L =>
      Real.exp (twist a (leafField τ α) σ))) →
    Measurable (fun τ : Tree d L => extra a τ σ)

def PPNZeroMeasurableStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (σ : Spin (Torus d L)),
    Measurable (fun τ : Tree d L => extra (amp d L i B) τ σ) →
    Measurable (fun env : Env d L => PP.zeroH p i B env σ)

def PPNFromAtomsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L))
    (g : Env d L → Law (Spin (Torus d L))) (H : Env d L → Spin (Torus d L) → ℝ),
    (∀ env σ, PP.mass (g env) σ = PP.atom B (H env) σ) →
    (∀ σ, Measurable (fun env => H env σ)) → Measurable g

def PPNMeasurableStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    Measurable (PP.G p i B)

def PPNTestStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (env : Env d L),
    (∀ σ, PP.negatives B σ = ∅ ↔ σ ∈ pinEvent B) →
    (∀ σ, PP.mass (PP.G p i B env) σ = PP.atom B (PP.zeroH p i B env) σ) →
    ∀ last A : Finset (Torus d L), numerator p i B (PP.test B last) env A =
      if A = ∅ then PP.avg (PP.G p i B env) last else 0

def PPNColumnStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ c ∈ incident B, amplitudes p (torusK d L) c = Real.sqrt (PP.v p d)) →
    ∀ (z : Noise (Torus d L)) (A : Finset (Torus d L)) (σ : Spin (Torus d L)),
      σ ∈ pinEvent B → ∀ c : Features (Torus d L),
        amplitudes p (torusK d L) c * PP.zeroPins B z c *
          (feature (PP.force B A σ) c - feature σ c) =
        PP.delta B A σ c * (Real.sqrt (PP.v p d) * z c)

def PPNExtraForceStatement : Prop :=
  ∀ (i : System) (d : Dim) (L : Side) (B A : Finset (Torus d L)) (τ : Tree d L)
    (σ : Spin (Torus d L)),
    extra (amp d L i B) τ (PP.force B A σ) = extra (amp d L i B) τ σ

def PPNTiltStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B A : Finset (Torus d L))
    (env : Env d L) (σ : Spin (Torus d L)),
    extra (amp d L i B) env.2 (PP.force B A σ) = extra (amp d L i B) env.2 σ →
    (∀ c : Features (Torus d L),
      amplitudes p (torusK d L) c * PP.zeroPins B env.1 c *
        (feature (PP.force B A σ) c - feature σ c) =
      PP.delta B A σ c * (Real.sqrt (PP.v p d) * env.1 c)) →
    Real.exp (PP.zeroH p i B env (PP.force B A σ)) =
      Real.exp (PP.zeroH p i B env σ) * PP.tilt p d (PP.delta B A σ) env.1

def PPNBlockStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B A : Finset (Torus d L))
    (env : Env d L),
    (∀ σ, PP.mass (PP.G p i B env) σ = PP.atom B (PP.zeroH p i B env) σ) →
    (∀ F : Spin (Torus d L) → ℝ, (∑ σ, if PP.negatives B σ = A then F σ else 0) =
      ∑ σ, if σ ∈ pinEvent B then F (PP.force B A σ) else 0) →
    (∀ σ ∈ pinEvent B, Real.exp (PP.zeroH p i B env (PP.force B A σ)) =
      Real.exp (PP.zeroH p i B env σ) * PP.tilt p d (PP.delta B A σ) env.1) →
    numerator p i B (fun _ => 1) env A =
      ∑ σ, PP.mass (PP.G p i B env) σ * PP.tilt p d (PP.delta B A σ) env.1

def PPNBlocksStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (env : Env d L) (A : Finset (Torus d L)), A ⊆ B →
    numerator p i B (fun _ => 1) env A =
      ∑ σ, PP.mass (PP.G p i B env) σ * PP.tilt p d (PP.delta B A σ) env.1

def PPNModelStatement : Prop :=
  ∀ (p : Parameters) (i : System) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    Measurable (PP.G p i B) ∧ ∀ env : Env d L,
      (∀ last A : Finset (Torus d L), numerator p i B (PP.test B last) env A =
        if A = ∅ then PP.avg (PP.G p i B env) last else 0) ∧
      ∀ A : Finset (Torus d L), A ⊆ B →
        numerator p i B (fun _ => 1) env A =
          ∑ σ, PP.mass (PP.G p i B env) σ * PP.tilt p d (PP.delta B A σ) env.1

end Parisi
