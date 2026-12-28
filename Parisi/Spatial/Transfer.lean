module
public import Parisi.Spatial.Model

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Parisi.Spatial

variable {d : Dim} {L : Side}

abbrev DisorderTest (d : Dim) (L : Side) := Noise (Torus d L) → Test d L

def fill (n : ℕ) (s : Fin n → Spin (Torus d L)) : Config d L :=
  fun i => if h : i < n then s ⟨i,h⟩ else fun _ => true

def envelope (n : ℕ) (F : DisorderTest d L) (z : Noise (Torus d L)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s : Fin n → Spin (Torus d L) =>
    |F z (fill n s)|

def samples (p : Parameters) (i : System) (B D : Finset (Torus d L))
    (F : DisorderTest d L) : ℝ :=
  markedAverage p (torusK d L) (amp d L i D) B F

def ByNoise (Z : Finset (Features (Torus d L))) (F : DisorderTest d L) : Prop :=
  ∀ z w, (∀ c ∈ Z, z c = w c) → F z = F w

def singleTransfer (p : Parameters) (C : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (Z : Finset (Features (Torus d L))) (F : DisorderTest d L),
    Measurable (Function.uncurry F) → (∀ z, First 1 (F z)) → ByNoise Z F →
    (∀ c ∈ Z, 0 < amplitudes p (torusK d L) c) →
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (fun z => envelope 1 F z ^ 2) μ →
    |samples p .auxiliary ∅ ∅ F - samples p .original ∅ ∅ F| ≤
      C * Real.rpow (kappa d) (1 / 4 : ℝ) * Real.sqrt Z.card *
      Real.sqrt (∫ z, envelope 1 F z ^ 2 ∂μ)

def removalBound (p : Parameters) (C : ℝ) (d : Dim) (L : Side) : Prop :=
  ∀ (B : Finset (Torus d L)) (n : ℕ), 1 ≤ n →
    ∀ F : DisorderTest d L, Measurable (Function.uncurry F) → (∀ z, First n (F z)) →
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (envelope n F) μ →
    ∀ P : Finset (Torus d L), P = ∅ ∨ P = B →
      |samples p .auxiliary P ∅ F - samples p .auxiliary P B F| ≤
        C * n ^ 2 * B.card * kappa d * ∫ z, envelope n F z ∂μ

def incident (B : Finset (Torus d L)) : Finset (Features (Torus d L)) :=
  Finset.univ.filter fun c => match c with
  | .inl _ => False
  | .inr e => 0 < edgeEntry (torusK d L) e ∧ ∃ x ∈ B, x ∈ e.val

def tiltField (p : Parameters) (B : Finset (Torus d L)) (y : Torus d L)
    (z : Noise (Torus d L)) : ℝ :=
  ∑ e : Edge (Torus d L), if Sum.inr e ∈ incident B ∧ y ∈ e.val then
    amplitudes p (torusK d L) (.inr e) * z (.inr e) else 0

def tiltVar (p : Parameters) (B : Finset (Torus d L)) (y : Torus d L) : ℝ :=
  ∑ x ∈ B, p.t * torusK d L x y

def likelihood (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L)) : ℝ :=
  ∏ y ∈ Bᶜ,
    let v := tiltVar p B y
    let h := Real.sqrt p.γ * z (.inl y)
    Real.sqrt (p.γ / (p.γ + v)) *
      Real.exp (h ^ 2 / (2*p.γ) - (h + tiltField p B y z) ^ 2 / (2*(p.γ + v)))

def incidentWeight (B : Finset (Torus d L)) (W : Noise (Torus d L) → ℝ) : Prop :=
  Measurable W ∧ ∀ z w, (∀ c ∈ incident B, z c = w c) → W z = W w

def likelihoodFacts (p : Parameters) (B : Finset (Torus d L)) : Prop :=
  let μ := (iid (Features (Torus d L))).toMeasure
  let U := likelihood p B
  let r := fun y => Real.sqrt (tiltVar p B y / (p.γ + tiltVar p B y))
  (∀ q : ℝ, 0 < q → (∀ y ∉ B, q * r y < 1) →
    Integrable (fun z => Real.rpow (U z) q) μ ∧
    (∫ z, Real.rpow (U z) q ∂μ) =
      ∏ y ∈ Bᶜ, Real.rpow (1 - r y ^ 2) (q/2) / Real.sqrt (1 - q^2 * r y ^ 2)) ∧
  (∀ q : ℝ, 0 < q → q^2 * p.t * B.card ≤ p.γ * d.val →
    Integrable (fun z => Real.rpow (U z) q) μ ∧
    (∫ z, Real.rpow (U z) q ∂μ) ≤ Real.exp (q^2 * p.t * B.card / p.γ)) ∧
  (∀ (i : System) (F : Law (Spin (Torus d L)) → ℝ) (W : Noise (Torus d L) → ℝ),
    Measurable F → (∀ G, |F G| ≤ 1) → incidentWeight B W → (∀ z, |W z| ≤ 1) →
    let G := (auxSpin p (torusK d L) (amp d L i B)).conditionPlus B
    (∫ env, U env.1 * W env.1 * F (G env) ∂ambient d L) =
      (∫ z, W z ∂μ) * ∫ env, F (G env) ∂ambient d L)

def numerator (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (env : Env d L) (A : Finset (Torus d L)) : ℝ :=
  let z := fun c => match c with
    | Sum.inl x => if x ∈ B then 0 else env.1 c
    | Sum.inr _ => env.1 c
  let H := (auxSpin p (torusK d L) (amp d L i B)).hamiltonian (z,env.2)
  let neg := fun σ : Spin (Torus d L) => B.filter (fun x => σ x = false)
  (∑ σ, if neg σ = A then F σ * Real.exp (H σ) else 0) /
    (∑ σ, if neg σ = ∅ then Real.exp (H σ) else 0)

def coeff (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Spin (Torus d L) → ℝ) (α : B → ℕ) (env : Env d L) : ℝ :=
  let q := ∑ z, α z
  ∑ j ∈ Finset.range (q+1),
    ∑ A ∈ B.powerset, ∑ D : Fin j → {S : Finset (Torus d L) // S ⊆ B ∧ S.Nonempty},
      if ∀ x : B, (if x.val ∈ A then 1 else 0) +
          (∑ l, if x.val ∈ (D l).val then 1 else 0) = α x then
        (-1:ℝ)^j * numerator p i B F env A *
          ∏ l, numerator p i B (fun _ => 1) env (D l).val
      else 0

def coefficientTransfer (p : Parameters) (C : ℝ) (B : Finset (Torus d L)) : Prop :=
  ∀ (F : Spin (Torus d L) → ℝ) (α : B → ℕ) (W : Noise (Torus d L) → ℝ),
    (∀ σ, |F σ| ≤ 1) → (∑ x, α x) ≤ B.card → incidentWeight B W →
    let μ := (iid (Features (Torus d L))).toMeasure
    Integrable (fun z => W z ^ 4) μ →
    let f := fun (i : System) (env : Env d L) =>
      likelihood p B env.1 * W env.1 * coeff p i B F α env
    (∀ i, Integrable (f i) (ambient d L)) ∧
    |(∫ env, f .auxiliary env ∂ambient d L) - (∫ env, f .original env ∂ambient d L)| ≤
      Real.rpow (∫ z, W z ^ 4 ∂μ) (1/4:ℝ) *
        Real.exp (C * (B.card : ℝ)^3 - (Real.log d.val)^2)

def character (T : Finset (Torus d L)) (σ : Spin (Torus d L)) : ℝ :=
  ∏ z ∈ T, sign (σ z)

def ConnectedBlock (S : Finset (Torus d L)) : Prop :=
  S.Nonempty ∧ ∀ A : Finset (Torus d L), A ⊂ S → A.Nonempty →
    ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ torusDist x y = 1

def Blocks {k : ℕ} (B : Finset (Torus d L))
    (S T : Fin k → Finset (Torus d L)) : Prop :=
  (∀ j, S j ⊆ B ∧ ConnectedBlock (S j) ∧ Disjoint (T j) B ∧
     ∀ z ∈ T j, ∃ x ∈ S j, torusDist x z = 1) ∧
  (∀ j l, j ≠ l → Disjoint (S j) (S l) ∧
    ∃ x ∈ S j, ∃ y ∈ S l, torusDist x y = 1)

def productTransfer (p : Parameters) (C : ℝ) (B : Finset (Torus d L)) : Prop :=
  ∀ (k : ℕ) (S T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)),
    Blocks B S T → Disjoint last B →
    let F := fun σ : Config d L => character last (σ k) *
        ∏ j, character (T j) (σ j.val)
    |expect p .original B F - expect p .auxiliary B F| ≤
      Real.exp (C * ((B.card : ℝ)^3 +
        ((B.card : ℝ)^2 + ∑ j, ((T j).card : ℝ)) * Real.log d.val) - (Real.log d.val)^2)

def nearPins (B : Finset (Torus d L)) : Prop := ∀ x ∈ B, radius x ≤ 3

def symmetricPins (B : Finset (Torus d L)) : Prop :=
  ∀ x ∈ B, unit d L - x ∈ B

def starBudget (m n : ℕ) : ℕ := 2*m*(n + m + 1) + 2

def starFootprint (m n : ℕ) (B W : Finset (Torus d L)) : Prop :=
  W.card = n ∧ (∀ x ∈ W, radius x = 1) ∧ Disjoint W B ∧
  nearPins B ∧ symmetricPins B ∧ 0 ∈ B ∧ unit d L ∈ B ∧ B.card ≤ starBudget m n

def smallError (d : Dim) : ℝ := Real.exp (-(Real.log d.val)^2 / 2)

def referenceBound (p : Parameters) (m : ℕ) (B W : Finset (Torus d L)) (e : ℝ) : Prop :=
  ∀ F : Test d L, UnitTest F → AtSites m W F →
    |expect p .original B F - expect p .auxiliary B F| ≤ e

def evenDiff (p : Parameters) (B : Finset (Torus d L)) (j : ℕ) : ℝ :=
  let F := fun σ => (grad d L σ 0)^(2*j)
  |expect p .original B F - expect p .auxiliary B F|

end Parisi.Spatial
