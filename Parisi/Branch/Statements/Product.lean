module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
namespace Parisi
namespace Branch

variable {X : Type} {n : ℕ}

def prob [Fintype X] (w : X → ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

def mass (w : X → ℝ) (u : Fin n → X) : ℝ := ∏ j, w (u j)

def avg [Fintype X] (w f : X → ℝ) : ℝ := ∑ x, w x * f x

def cavg [Fintype X] (w : X → ℝ) (f : X → ℂ) : ℂ := ∑ x, (w x : ℂ) * f x

def other (M : X → ℝ) (u : Fin n → X) (j : Fin n) : ℝ :=
  if j.val = 0 then 0 else M (u j)

def tail (M : X → ℝ) (u : Fin n → X) : ℝ := ∑ j, other M u j

def dens (M : X → ℝ) (m s : ℝ) (u : Fin n → X) : ℝ :=
  (∏ j, (1 + s * other M u j)) / (1 + s * m) ^ n

def slope (M : X → ℝ) (m : ℝ) (u : Fin n → X) : ℝ := tail M u - n * m

def rem (M : X → ℝ) (m s : ℝ) (u : Fin n → X) : ℝ :=
  dens M m s u - 1 - s * slope M m u

def errorFactor (n : ℕ) : ℝ := 1 + 2 * (n : ℝ) ^ 2

def response [Fintype X] (w M : X → ℝ) (E : (Fin n → X) → ℂ) (s : ℝ) : ℂ :=
  cavg (mass w) fun u => E u * (dens M (avg w M) s u : ℂ)

def coeff [Fintype X] (w M : X → ℝ) (E : (Fin n → X) → ℂ) (b : Bool) : ℂ :=
  cavg (mass w) fun u => E u * (↑(if b then slope M (avg w M) u else 1) : ℂ)

def facts [Fintype X] (w M : X → ℝ) (n : ℕ) : Prop :=
  prob (mass (n := n) w) ∧ 0 ≤ avg w M ∧
  avg (mass (n := n) w) (tail M) = ((n : ℝ) - 1) * avg w M ∧
  ∀ s : ℝ, 0 ≤ s →
    (∀ u : Fin n → X, 0 ≤ dens M (avg w M) s u) ∧
    avg (mass (n := n) w) (dens M (avg w M) s) = 1 / (1 + s * avg w M)

def smallError [Fintype X] (w M : X → ℝ) (n : ℕ) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    avg (mass (n := n) w) (fun u => |rem M (avg w M) s u|) ≤
      errorFactor n * (s * avg w M) ^ 2

def taylor [Fintype X] (w M : X → ℝ) (E : (Fin n → X) → ℂ) (B : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    ‖response w M E s‖ ≤ B ∧
    ‖response w M E s - coeff w M E false - (s : ℂ) * coeff w M E true‖ ≤
      B * errorFactor n * (s * avg w M) ^ 2

end Branch
open Branch

def BranchProductStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w : X → ℝ), prob w →
    prob (mass (n := n) w) ∧
    ∀ f : Fin n → X → ℝ,
      avg (mass w) (fun u => ∏ j, f j (u j)) = ∏ j, avg w (f j)

def BranchMarginalStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w : X → ℝ), prob w →
    (∀ f : Fin n → X → ℝ, avg (mass w) (fun u => ∏ j, f j (u j)) = ∏ j, avg w (f j)) →
    ∀ (j : Fin n) (M : X → ℝ), avg (mass (n := n) w) (fun u => M (u j)) = avg w M

def BranchTailStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ), 1 ≤ n →
    (∀ j : Fin n, avg (mass (n := n) w) (fun u => M (u j)) = avg w M) →
    avg (mass (n := n) w) (tail M) = ((n : ℝ) - 1) * avg w M

def BranchTotalStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ), 1 ≤ n → prob w →
    (∀ x, 0 ≤ M x) →
    (∀ f : Fin n → X → ℝ, avg (mass w) (fun u => ∏ j, f j (u j)) = ∏ j, avg w (f j)) →
    0 ≤ avg w M ∧ ∀ s : ℝ, 0 ≤ s →
      (∀ u : Fin n → X, 0 ≤ dens M (avg w M) s u) ∧
      avg (mass (n := n) w) (dens M (avg w M) s) = 1 / (1 + s * avg w M)

def BranchFactsStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ), 1 ≤ n → prob w →
    (∀ x, 0 ≤ M x) → facts w M n

def BranchCrossStatement : Prop :=
  ∀ (n : ℕ) (f : Fin n → ℝ) (s : ℝ), (∀ j, 0 ≤ f j) → 0 ≤ s →
    1 + s * (∑ j, f j) ≤ ∏ j, (1 + s * f j)

def BranchInverseStatement : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → 1 - n * x ≤ ((1 + x) ^ n)⁻¹

def BranchNegativeStatement : Prop :=
  ∀ (n : ℕ) (s m T P : ℝ), 0 ≤ s → 0 ≤ m → 0 ≤ T →
    1 + s*T ≤ P → 1 - n * (s*m) ≤ ((1 + s*m) ^ n)⁻¹ →
    let r := P / (1 + s*m)^n - 1 - s * (T - n*m)
    |r| ≤ r + 2 * n * (s*m) * s * T

def BranchPointStatement : Prop :=
  ∀ (X : Type) (n : ℕ) (M : X → ℝ) (m s : ℝ), (∀ x, 0 ≤ M x) → 0 ≤ m → 0 ≤ s →
    ∀ u : Fin n → X, |rem M m s u| ≤ rem M m s u + 2 * n * (s*m) * s * tail M u

def BranchSignedStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ), facts w M n →
    ∀ s : ℝ, 0 ≤ s →
      avg (mass (n := n) w) (rem M (avg w M) s) =
        (s * avg w M)^2 / (1 + s * avg w M)

def BranchAbsoluteStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ), facts w M n →
    ∀ s : ℝ, 0 ≤ s →
      let m := avg w M
      (∀ u : Fin n → X, |rem M m s u| ≤ rem M m s u + 2 * n * (s*m) * s * tail M u) →
      avg (mass (n := n) w) (rem M m s) = (s*m)^2 / (1+s*m) →
      avg (mass (n := n) w) (fun u => |rem M m s u|) ≤ errorFactor n * (s*m)^2

def BranchRemainderStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ), 1 ≤ n → prob w →
    (∀ x, 0 ≤ M x) → facts w M n ∧ smallError w M n

def BranchTransferStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ) (E : (Fin n → X) → ℂ) (B : ℝ),
    0 ≤ B → (∀ u, ‖E u‖ ≤ B) → facts w M n → smallError w M n → taylor w M E B

def BranchTaylorStatement : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ) (E : (Fin n → X) → ℂ) (B : ℝ),
    1 ≤ n → prob w → (∀ x, 0 ≤ M x) → 0 ≤ B → (∀ u, ‖E u‖ ≤ B) →
      facts w M n ∧ taylor w M E B

end Parisi
