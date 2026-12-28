module
public import Parisi.Spatial.Iteration

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial

def oeCost (c : ℝ) : ℝ := 16 * (c + 1)
def oeExponent (A : ℕ) (S T : ℝ) : ℝ := S + T + 2 * (A : ℝ)^2

def oeEta (d : Dim) : Prop := 0 ≤ eta d ∧ eta d ≤ 1/2

def oeFloor (d : Dim) (L : Side) (m : ℕ) : Prop :=
  ∀ (p : Parameters) (i : System),
    Real.sqrt (rho d L) ≤ eta d * hMoment p d L i m

def oeFreeRate {d : Dim} {L : Side} (p : Parameters) (C : ℝ) (i : System)
    (F : Field d L) (j m n v R : ℕ) : ℝ :=
  v * wordCost C n m * (1 + 3*(R:ℝ))^m * weightedError p i F j m

def oePinRate (p : Parameters) (S T : ℝ) (d : Dim) (L : Side) (i : System) (m : ℕ) : ℝ :=
  2 * budget d (S+T) m * (eta d * hMoment p d L i m)

def oeExchangeStatement : Prop :=
  ∀ P X U V Y a b z : ℝ, |2*P - X - U| ≤ a → |X - V - Y| ≤ b → |Y| ≤ z →
    |P - (1/2 * U + 1/2 * V)| ≤ (a + b + z)/2

def oeWordStatement : Prop :=
  ∀ (c : ℝ) (n m : ℕ), 0 < c → 1 ≤ n → 4 ≤ m →
    let W := wordCost (oeCost c) n m
    16 * wordCost c n m ≤ W ∧ 16 ≤ W ∧ (2:ℝ)^(4*m+2) ≤ W

def oeLogRankStatement : Prop :=
  ∀ (x : ℝ) (m : ℕ), 4 ≤ x → (m:ℝ) ≤ Real.rpow x (1/6:ℝ) →
    Real.log 2 + 2*((m:ℝ)+1)*x ≤ x^6 / 2

def oeExpRankStatement : Prop :=
  ∀ (d : Dim) (m : ℕ), 4 ≤ Real.log d.val →
    Real.log 2 + 2*((m:ℝ)+1)*Real.log d.val ≤ (Real.log d.val)^6 / 2 →
    Real.sqrt (2 * Real.exp (-(Real.log d.val)^6 / 2)) ≤
      eta d * Real.rpow d.val (-(m:ℝ))

def oeRankStatement : Prop :=
  ∀ (d : Dim) (L : Side), 4 ≤ Real.log d.val → SpectrumFacts d L →
    oeEta d ∧ ∀ m : ℕ, momentRange d m → oeFloor d L m

def oeWeightsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (j m : ℕ),
    oeEta d → oeFloor d L m →
    0 ≤ wRow d j ∧ 0 ≤ w d j ∧ 0 ≤ hMoment p d L i m ∧
      Real.sqrt (rho d L) ≤ w d j * hMoment p d L i m

def oeFreeArithmeticStatement : Prop :=
  ∀ (u o w h g f r H W K v R Z : ℝ),
    0 ≤ u → 0 ≤ o → 0 ≤ w → 0 ≤ h → 0 ≤ g → 0 ≤ f → r ≤ w*h →
    0 ≤ H → 16 * H ≤ W → 16 ≤ W → 0 ≤ K → K ≤ W →
    1 ≤ v → 0 ≤ R → 1 + 3*R ≤ Z →
    (3*u*o + v*K*r*f + H*Z*(u*o+w*h*f) + H*(6*R*w*g*f))/2 ≤
      v*W*Z*(u*o+w*(g+h)*f)

def oeFreeBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (F : Field d L)
    (c : ℝ) (j m n v R : ℕ), 0 < c → 4 ≤ m → 1 ≤ n → 1 ≤ v →
    oeEta d → oeFloor d L m → 0 ≤ osc p i F →
    (3 * wRow d j * osc p i F + shortSize m v * Real.sqrt (rho d L) * rms p i F +
      tailSize p c i F m n j R +
      wordCost c n m * (6 * R * w d j * Real.sqrt (g p d L i) * rms p i F))/2 ≤
        oeFreeRate p (oeCost c) i F j m n v R

def oeFreeErrorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (F : Field d L)
    (c : ℝ) (j m n v R : ℕ), 0 < c → 4 ≤ m → 1 ≤ n → 1 ≤ v →
    oeEta d → oeFloor d L m → 0 ≤ osc p i F →
    ∀ P X U V Y : ℝ,
      |2*P - X - U| ≤ 3 * wRow d j * osc p i F +
        shortSize m v * Real.sqrt (rho d L) * rms p i F →
      |X - V - Y| ≤ tailSize p c i F m n j R →
      |Y| ≤ wordCost c n m * (6 * R * w d j * Real.sqrt (g p d L i) * rms p i F) →
      |P - (1/2 * U + 1/2 * V)| ≤ oeFreeRate p (oeCost c) i F j m n v R

def oePinBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (m : ℕ) (S T : ℝ),
    0 < S → 0 < T → oeFloor d L m →
    (budget d S m * Real.sqrt (rho d L) +
      budget d T m * (eta d * hMoment p d L i m + Real.sqrt (rho d L)) + 0)/2 ≤
      oePinRate p S T d L i m

def oePinErrorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (m : ℕ) (S T : ℝ),
    0 < S → 0 < T → oeFloor d L m → ∀ P X U V : ℝ,
    |2*P - X - U| ≤ budget d S m * Real.sqrt (rho d L) →
    |X - V| ≤ budget d T m * (eta d * hMoment p d L i m + Real.sqrt (rho d L)) →
    |P - (1/2 * U + 1/2 * V)| ≤ oePinRate p S T d L i m

def oePinFactorStatement : Prop :=
  ∀ (d : Dim) (A m b n v R : ℕ), extended d A m b n v R →
    2 * (v : ℝ) ≤ budget d (2 * (A:ℝ)^2) m

def oePinProductStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (S T : ℝ)
    (A m v : ℕ), 2 * (v:ℝ) ≤ budget d (2 * (A:ℝ)^2) m → oeFloor d L m →
    ∀ q : ℝ, 0 ≤ q → q ≤ v →
    q * oePinRate p S T d L i m ≤ budget d (oeExponent A S T) m * eta d * hMoment p d L i m

def oePinTotalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (S T : ℝ)
    (A m b n v R : ℕ), extended d A m b n v R → oeFloor d L m →
    ∀ q : ℝ, 0 ≤ q → q ≤ v →
    q * oePinRate p S T d L i m ≤ budget d (oeExponent A S T) m * eta d * hMoment p d L i m

def oeFreeTotalStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (F : Field d L)
    (C : ℝ) (j m n v R : ℕ), 0 < C → oeEta d → 0 ≤ osc p i F →
    ∀ q : ℝ, 0 ≤ q → q ≤ v →
    q * oeFreeRate p C i F j m n v R ≤
      (v:ℝ)^2 * wordCost C n m * (1 + 3*(R:ℝ))^m * weightedError p i F j m

end Parisi
