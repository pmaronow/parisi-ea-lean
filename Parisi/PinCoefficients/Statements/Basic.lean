module
public import Parisi.PinCoefficients.Statements.Base

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Spatial PC

def PCExtraStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (σ : Spin (Torus d L)),
    Measurable (fun t => extra a t σ)

def PCHamiltonianStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (a : Vec d L) (σ : Spin (Torus d L)),
    Measurable (fun e => (auxSpin p (torusK d L) a).hamiltonian e σ)

def PCAdditiveStatement : Prop :=
  PCExtraStatement → PCHamiltonianStatement

def PCNumeratorMeasStatement : Prop :=
  PCHamiltonianStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Spin (Torus d L) → ℝ) (A : Finset (Torus d L)),
    Measurable (fun e => numerator p i B F e A)

def PCValueStatement : Prop :=
  PCHamiltonianStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Spin (Torus d L) → ℝ),
    Measurable (value p i B F) ∧ ((∀ σ, |F σ| ≤ 1) → ∀ e, |value p i B F e| ≤ 1)

def PCLikelihoodStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    Measurable (likelihood p B) ∧ (∀ z, 0 < likelihood p B z)

def PCStarCountStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    (∀ x y : Torus d L, torusDist x y = torusDist y x) →
    (∀ x : Torus d L, (neighbors x).val.card = 2 * d.val ∧
      ∀ y, y ∈ (neighbors x).val ↔ torusDist x y = 1) →
    ∀ x : Torus d L, (incident {x}).card ≤ 2 * d.val

def PCUnionCountStatement : Prop :=
  ∀ (d : Dim) (L : Side), (∀ x : Torus d L, (incident {x}).card ≤ 2 * d.val) →
    ∀ B : Finset (Torus d L), (incident B).card ≤ 2 * d.val * B.card

def PCRealPartStatement : Prop :=
  (∀ (I : Type) [Fintype I] (a : I → ℂ),
    Integrable (fun z : I → ℝ => Complex.exp (∑ i, a i * ↑(z i))) (iid I).toMeasure ∧
    (∫ z : I → ℝ, Complex.exp (∑ i, a i * ↑(z i)) ∂(iid I).toMeasure) =
      Complex.exp ((∑ i, a i ^ 2) / 2)) → PCNormalStatement

end Parisi
