module
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace Parisi
open Spatial
namespace PC

variable {d : Dim} {L : Side}

abbrev NonemptyPart (B : Finset (Torus d L)) :=
  {A : Finset (Torus d L) // A ⊆ B ∧ A.Nonempty}

def tau (d : Dim) : ℝ := Real.exp (-(Real.log d.val)^2)

def scaleAt (p : Parameters) (B : Finset (Torus d L)) (y : B → ℝ) : Noise (Torus d L) :=
  fun c => match c with
  | .inl x => if h : x ∈ B then -(Real.log (tau d * y ⟨x,h⟩)) / (2 * Real.sqrt p.γ) else 0
  | .inr _ => 0

def move (a : Noise (Torus d L)) (e : Env d L) : Env d L := (e.1 + a, e.2)

def density (a z : Noise (Torus d L)) : ℝ :=
  Real.exp ((∑ c, a c * z c) - (∑ c, a c ^ 2) / 2)

def value (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (e : Env d L) : ℝ :=
  let H := (auxSpin p (torusK d L) (amp d L i B)).hamiltonian e
  (∑ σ, F σ * Real.exp (H σ)) / (∑ σ, Real.exp (H σ))

def fourth (W : Noise (Torus d L) → ℝ) : ℝ :=
  Real.rpow (∫ z, W z ^ 4 ∂(iid (Features (Torus d L))).toMeasure) (1/4:ℝ)

def gridMean (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ) (y : B → ℝ) : ℝ :=
  ∫ e, likelihood p B e.1 * W e.1 * value p i B F (move (scaleAt p B y) e) ∂ambient d L

def mono {ι : Type} [Fintype ι] (β : ι → ℕ) (y : ι → ℝ) : ℝ :=
  ∏ x, y x ^ β x

def field (p : Parameters) (B : Finset (Torus d L)) (e : Env d L) : B → ℝ :=
  fun x => Real.exp (-2 * Real.sqrt p.γ * e.1 (.inl x.val))

def box (ι : Type) [Fintype ι] (q : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range (q+1)).filter (fun β => (∑ x, β x) ≤ q)

def capN (p : Parameters) (i : System) (B : Finset (Torus d L)) (k : ℕ)
    (e : Env d L) : ℝ :=
  ∑ A ∈ B.powerset, |numerator p i B (fun _ => 1) e A| ^ k

def capH (p : Parameters) (B : Finset (Torus d L)) (k : ℕ) (e : Env d L) : ℝ :=
  ∑ A ∈ B.powerset, (∏ x : B, if x.val ∈ A then field p B e x else 1) ^ k

def count (b q : ℕ) : ℝ := ((q:ℝ)+2) * 2 ^ (b * (q+2))

end PC
open PC

def PCBasicStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    IsProbabilityMeasure (treeLaw d L) ∧ IsProbabilityMeasure (ambient d L) ∧
    Measurable (likelihood p B) ∧ (∀ z, 0 < likelihood p B z) ∧
    ∀ (i : System) (F : Spin (Torus d L) → ℝ),
      (∀ A, Measurable (fun e => numerator p i B F e A)) ∧ Measurable (value p i B F) ∧
      ((∀ σ, |F σ| ≤ 1) → ∀ e, |value p i B F e| ≤ 1)

def PCIncidentStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)), (incident B).card ≤ 2 * d.val * B.card

def PCNormalStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ),
    Integrable (fun z => Real.exp (∑ i, a i * z i)) (iid I).toMeasure ∧
    (∫ z, Real.exp (∑ i, a i * z i) ∂(iid I).toMeasure) = Real.exp ((∑ i, a i ^ 2) / 2)

def PCGridTranslateStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Noise (Torus d L)) (G : Env d L → ℝ), Measurable G →
    (Integrable (fun e => G (move a e)) (ambient d L) ↔
      Integrable (fun e => PC.density a e.1 * G e) (ambient d L)) ∧
    (∫ e, G (move a e) ∂ambient d L) = ∫ e, PC.density a e.1 * G e ∂ambient d L

def PCGridStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ (L : Side) (B : Finset (Torus d L)),
    (B.card:ℝ) ≤ Real.sqrt (Real.log d.val) →
    ∀ (F : Spin (Torus d L) → ℝ) (W : Noise (Torus d L) → ℝ) (y : B → ℝ),
      (∀ σ, |F σ| ≤ 1) → incidentWeight B W →
      Integrable (fun z => W z ^ 4) (iid (Features (Torus d L))).toMeasure →
      (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) →
      |gridMean p .auxiliary B F W y - gridMean p .original B F W y| ≤
        fourth W * Real.exp (-(Real.log d.val)^5 / 8)

def PCMomentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ W, incidentWeight B W → (∀ z, 0 ≤ W z) →
      Integrable W (iid (Features (Torus d L))).toMeasure →
      Integrable (fun e => likelihood p B e.1 * W e.1) (ambient d L) ∧
      (∫ e, likelihood p B e.1 * W e.1 ∂ambient d L) =
        ∫ z, W z ∂(iid (Features (Torus d L))).toMeasure) ∧
    ∀ (i : System) (F : Spin (Torus d L) → ℝ), (∀ σ, |F σ| ≤ 1) →
    ∀ A, A ⊆ B → ∀ n : ℕ, 1 ≤ n →
      let f := fun e : Env d L => likelihood p B e.1 * |numerator p i B F e A| ^ n
      Integrable f (ambient d L) ∧ (∫ e, f e ∂ambient d L) ≤
        Real.exp (2 * p.t * (n:ℝ)^2 * B.card)

def PCExpansionStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Spin (Torus d L) → ℝ), (∀ σ, |F σ| ≤ 1) →
    (∀ (β : B → ℕ) (e : Env d L),
      let k := ∑ x, β x
      |coeff p i B F β e| ≤ count B.card k * capN p i B (k+1) e) ∧
    ∀ q : ℕ, q ≤ B.card → ∀ y : B → ℝ, (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) →
      tau d * ((B.card:ℝ)+1) ≤ 1 → ∀ e,
      |value p i B F (move (scaleAt p B y) e) -
        ∑ β ∈ box B q, tau d ^ (∑ x, β x) * mono β y *
          mono β (field p B e) * coeff p i B F β e| ≤
        (if B.card = 0 then 0 else count B.card q * (tau d * ((B.card:ℝ)+1)) ^ (q+1)) *
          capN p i B (q+1) e * capH p B (q+1) e

end Parisi
