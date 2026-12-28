module
public import Parisi.PinCoefficients.Statements.Base

@[expose] public section
noncomputable section
open scoped Classical
namespace Parisi
open Spatial
namespace PC

variable {d : Dim} {L : Side}

def expNeg (B : Finset (Torus d L)) (σ : Spin (Torus d L)) :=
  B.filter (fun x => σ x = false)

def expH0 (p : Parameters) (i : System) (B : Finset (Torus d L)) (e : Env d L) :
    Spin (Torus d L) → ℝ :=
  let z := fun c => match c with
    | Sum.inl x => if x ∈ B then 0 else e.1 c
    | Sum.inr _ => e.1 c
  (auxSpin p (torusK d L) (amp d L i B)).hamiltonian (z,e.2)

def expZ (p : Parameters) (i : System) (B : Finset (Torus d L)) (e : Env d L) : ℝ :=
  ∑ σ, if expNeg B σ = ∅ then Real.exp (expH0 p i B e σ) else 0

def expPart (B : Finset (Torus d L)) (s : B → ℝ) (A : Finset (Torus d L)) : ℝ :=
  ∏ x : B, if x.val ∈ A then s x else 1

def expPoly (B : Finset (Torus d L)) (n : Finset (Torus d L) → ℝ) (s : B → ℝ) : ℝ :=
  ∑ A ∈ B.powerset, n A * expPart B s A

def expPoint (p : Parameters) (B : Finset (Torus d L)) (e : Env d L) (y : B → ℝ) :
    B → ℝ := fun x => tau d * y x * field p B e x

abbrev ExpList (B : Finset (Torus d L)) (j : ℕ) := Fin j → NonemptyPart B

def expIdx (B : Finset (Torus d L)) {j : ℕ} (A : Finset (Torus d L)) (D : ExpList B j) :
    B → ℕ :=
  fun x => (if x.val ∈ A then 1 else 0) + ∑ l, if x.val ∈ (D l).val then 1 else 0

def expWeight (B : Finset (Torus d L)) {j : ℕ} (v : ℝ) (c : Finset (Torus d L) → ℝ)
    (D : ExpList B j) : ℝ :=
  (-1:ℝ) ^ j * v * ∏ l, c (D l).val

def expTerm (B : Finset (Torus d L)) {j : ℕ} (s : B → ℝ)
    (v : ℝ) (c : Finset (Torus d L) → ℝ) (A : Finset (Torus d L)) (D : ExpList B j) : ℝ :=
  expWeight B v c D * mono (expIdx B A D) s

def expFiber (B : Finset (Torus d L)) (q : ℕ) (n c : Finset (Torus d L) → ℝ)
    (β : B → ℕ) : ℝ :=
  ∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D : ExpList B j,
    if expIdx B A D = β then expWeight B (n A) c D else 0

def expHigh (B : Finset (Torus d L)) (q : ℕ) (n c : Finset (Torus d L) → ℝ)
    (s : B → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D : ExpList B j,
    if q < ∑ x, expIdx B A D x then expTerm B s (n A) c A D else 0

def expResidual (B : Finset (Torus d L)) (q : ℕ) (f : ℝ)
    (c : Finset (Torus d L) → ℝ) (s : B → ℝ) : ℝ :=
  ∑ D : ExpList B (q+1), expTerm B s f c ∅ D

def expSlots {V : Type} (q j : ℕ) (A : Finset V) : Prop :=
  j ≤ q ∨ (j = q+1 ∧ A = ∅)

def expMaxBound (B : Finset (Torus d L)) (h : Finset (Torus d L) → ℝ) (q : ℕ) : Prop :=
  ∀ (j : ℕ) (A : Finset (Torus d L)), A ⊆ B → expSlots q j A →
    ∀ D : ExpList B j, h A * (∏ l, h (D l).val) ≤ ∑ S ∈ B.powerset, h S ^ (q+1)

def expCard (B : Finset (Torus d L)) (q : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (q+1), ∑ _A ∈ B.powerset, ∑ _D : ExpList B j, (1:ℝ)) +
  ∑ _D : ExpList B (q+1), (1:ℝ)

def expScale (d : Dim) (b q : ℕ) : ℝ :=
  if b = 0 then 0 else (tau d * ((b:ℝ)+1)) ^ (q+1)

end PC
open PC

def PCExpShiftStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (e : Env d L) (y : B → ℝ), (∀ x, 0 < y x) →
    let H := (auxSpin p (torusK d L) (amp d L i B)).hamiltonian (move (scaleAt p B y) e)
    ∃ r : ℝ, 0 < r ∧ ∀ σ, Real.exp (H σ) =
      r * Real.exp (expH0 p i B e σ) * expPart B (expPoint p B e y) (expNeg B σ)

def PCExpFiberStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (i : System)
    (e : Env d L) (s : B → ℝ) (r : ℝ) (w : Spin (Torus d L) → ℝ),
    0 < expZ p i B e →
    (∀ σ, w σ = r * Real.exp (expH0 p i B e σ) * expPart B s (expNeg B σ)) →
    ∀ F : Spin (Torus d L) → ℝ, (∑ σ, F σ * w σ) =
      r * expZ p i B e * expPoly B (numerator p i B F e) s

def PCExpNormStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (i : System)
    (e : Env d L),
    let c := numerator p i B (fun _ => 1) e
    0 < expZ p i B e ∧ c ∅ = 1 ∧
      ∀ F : Spin (Torus d L) → ℝ, (∀ σ, |F σ| ≤ 1) →
        ∀ A, |numerator p i B F e A| ≤ c A

def PCExpRatioStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (i : System)
    (e e' : Env d L) (s : B → ℝ) (z : ℝ), 0 < z →
    let H := (auxSpin p (torusK d L) (amp d L i B)).hamiltonian e'
    (∀ F : Spin (Torus d L) → ℝ, (∑ σ, F σ * Real.exp (H σ)) =
      z * expPoly B (numerator p i B F e) s) →
    ∀ F : Spin (Torus d L) → ℝ, (∀ σ, |F σ| ≤ 1) →
      |value p i B F e'| ≤ 1 ∧
      value p i B F e' * expPoly B (numerator p i B (fun _ => 1) e) s =
        expPoly B (numerator p i B F e) s

def PCExpQuotientStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (i : System)
    (e : Env d L) (y : B → ℝ), (∀ x, 0 < y x) →
    ∀ F : Spin (Torus d L) → ℝ, (∀ σ, |F σ| ≤ 1) →
      let f := value p i B F (move (scaleAt p B y) e)
      let s := expPoint p B e y
      |f| ≤ 1 ∧ f * expPoly B (numerator p i B (fun _ => 1) e) s =
        expPoly B (numerator p i B F e) s

def PCExpDegreeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (j : ℕ)
    (A : Finset (Torus d L)) (D : ExpList B j),
    (j ≤ ∑ x, expIdx B A D x) ∧ ∀ x, expIdx B A D x ≤ j + 1

def PCExpProductStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (s : B → ℝ) (j : ℕ)
    (A : Finset (Torus d L)) (D : ExpList B j),
    mono (expIdx B A D) s = expPart B s A * ∏ l, expPart B s (D l).val

def PCExpGeometricStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℕ)
    (n c : Finset (Torus d L) → ℝ) (s : B → ℝ) (f : ℝ),
    c ∅ = 1 → f * expPoly B c s = expPoly B n s →
    (∀ (j : ℕ) (A : Finset (Torus d L)) (D : ExpList B j),
      mono (expIdx B A D) s = expPart B s A * ∏ l, expPart B s (D l).val) →
    f = (∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D : ExpList B j,
      expTerm B s (n A) c A D) + expResidual B q f c s

def PCExpStableStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∀ (j : ℕ) (A : Finset (Torus d L)) (D : ExpList B j), j ≤ ∑ x, expIdx B A D x) →
    ∀ (i : System) (F : Spin (Torus d L) → ℝ) (e : Env d L) (q : ℕ) (β : B → ℕ),
      (∑ x, β x) ≤ q →
      coeff p i B F β e =
        expFiber B q (numerator p i B F e) (numerator p i B (fun _ => 1) e) β

def PCExpCollectStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℕ)
    (n c : Finset (Torus d L) → ℝ) (s : B → ℝ) (C : (B → ℕ) → ℝ),
    (∀ β, (∑ x, β x) ≤ q → C β = expFiber B q n c β) →
    (∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D : ExpList B j,
      expTerm B s (n A) c A D) =
      (∑ β ∈ box B q, mono β s * C β) + expHigh B q n c s

def PCExpEvaluateStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (e : Env d L) (y : B → ℝ) (β : B → ℕ),
    mono β (expPoint p B e y) = tau d ^ (∑ x, β x) * mono β y * mono β (field p B e) ∧
    ((∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) →
      |mono β (expPoint p B e y)| ≤
        (tau d * ((B.card:ℝ)+1)) ^ (∑ x, β x) * mono β (field p B e))

def PCExpIdentityStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (i : System)
    (F : Spin (Torus d L) → ℝ), (∀ σ, |F σ| ≤ 1) →
    ∀ (e : Env d L) (y : B → ℝ), (∀ x, 0 < y x) → ∀ q : ℕ,
    let s := expPoint p B e y
    let f := value p i B F (move (scaleAt p B y) e)
    let c := numerator p i B (fun _ => 1) e
    |f| ≤ 1 ∧ f - (∑ β ∈ box B q, tau d ^ (∑ x, β x) * mono β y *
      mono β (field p B e) * coeff p i B F β e) =
      expHigh B q (numerator p i B F e) c s + expResidual B q f c s

def PCExpMaxStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (h : Finset (Torus d L) → ℝ),
    h ∅ = 1 → (∀ S, 0 ≤ h S) → ∀ q : ℕ, expMaxBound B h q

def PCExpAmplitudeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (e : Env d L) (q : ℕ),
    let c := numerator p i B (fun _ => 1) e
    expMaxBound B (fun A => |c A|) q →
    0 ≤ capN p i B (q+1) e ∧
    ∀ (j : ℕ) (A : Finset (Torus d L)), A ⊆ B → expSlots q j A →
      ∀ (D : ExpList B j) (v : ℝ), |v| ≤ c A →
        |expWeight B v c D| ≤ capN p i B (q+1) e

def PCExpScalingStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (e : Env d L) (q : ℕ) (y : B → ℝ),
    tau d * ((B.card:ℝ)+1) ≤ 1 →
    (∀ β, |mono β (expPoint p B e y)| ≤
      (tau d * ((B.card:ℝ)+1)) ^ (∑ x, β x) * mono β (field p B e)) →
    (∀ (j : ℕ) (A : Finset (Torus d L)) (D : ExpList B j),
      mono (expIdx B A D) (field p B e) =
        expPart B (field p B e) A * ∏ l, expPart B (field p B e) (D l).val) →
    expMaxBound B (expPart B (field p B e)) q →
    0 ≤ expScale d B.card q * capH p B (q+1) e ∧
    ∀ (j : ℕ) (A : Finset (Torus d L)), A ⊆ B → expSlots q j A →
      ∀ D : ExpList B j, q < ∑ x, expIdx B A D x →
        |mono (expIdx B A D) (expPoint p B e y)| ≤ expScale d B.card q * capH p B (q+1) e

def PCExpCardinalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℕ),
    expCard B q ≤ count B.card q

def PCExpBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (q : ℕ),
    expCard B q ≤ count B.card q →
    ∀ (U : (j : ℕ) → Finset (Torus d L) → ExpList B j → ℝ)
      (V : ExpList B (q+1) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ j, j ≤ q → ∀ A, A ⊆ B → ∀ D, |U j A D| ≤ M) →
      (∀ D, |V D| ≤ M) →
      |(∑ j ∈ Finset.range (q+1), ∑ A ∈ B.powerset, ∑ D, U j A D) + ∑ D, V D| ≤
        count B.card q * M

def PCExpCoefficientStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Spin (Torus d L) → ℝ), (∀ σ, |F σ| ≤ 1) →
    ∀ (β : B → ℕ) (e : Env d L),
      let q := ∑ x, β x
      |coeff p i B F β e| ≤ count B.card q * capN p i B (q+1) e

def PCExpRemainderStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (i : System) (F : Spin (Torus d L) → ℝ), (∀ σ, |F σ| ≤ 1) →
    ∀ (e : Env d L) (q : ℕ) (y : B → ℝ), (∀ x, 1 ≤ y x ∧ y x ≤ (B.card:ℝ)+1) →
      tau d * ((B.card:ℝ)+1) ≤ 1 →
    ∀ f : ℝ, |f| ≤ 1 →
      let c := numerator p i B (fun _ => 1) e
      let s := expPoint p B e y
      |expHigh B q (numerator p i B F e) c s + expResidual B q f c s| ≤
        count B.card q * (capN p i B (q+1) e * (expScale d B.card q * capH p B (q+1) e))

end Parisi
