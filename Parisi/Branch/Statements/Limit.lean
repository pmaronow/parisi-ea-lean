module
public import Parisi.Branch.Statements.Shift

@[expose] public section
noncomputable section
open Filter Topology
namespace Parisi
open Local Contracts
namespace Branch

def size (D : ℕ → System) (z : ∀ k, (D k).V → ℂ) (k : ℕ) : ℝ :=
  mean (fun i => ‖z k i‖)

def zeroLimit (f : ℕ → ℝ) : Prop := Tendsto f atTop (𝓝 0)

def Setup.site {n : ℕ} (d : Setup n) (D : ℕ → System) (hr : regular d.C D)
    (k : ℕ) (i : (D k).V) : Site n := ⟨d, D k, i, hr.1 k⟩

def Setup.S {n : ℕ} (d : Setup n) (D : ℕ → System) (hr : regular d.C D)
    (ε : ℝ) := size D (fun k i => (d.site D hr k i).shifted ε)

def Setup.T {n : ℕ} (d : Setup n) (D : ℕ → System) (hr : regular d.C D)
    (b : Bool) := size D (fun k i => (d.site D hr k i).result b)

def estimates (ε c J K : ℝ) (A B S : ℂ) : Prop :=
  ‖A‖ ≤ ‖S‖ + ε*c*J + K*ε^2 ∧ ε*c*‖B‖ ≤ ‖S‖ + ‖A‖ + K*ε^2

def averages (ε c J K A B S : ℝ) : Prop :=
  A ≤ S + ε*c*J + K*ε^2 ∧ ε*c*B ≤ S + A + K*ε^2

end Branch
open Branch

def BranchFactorLimitStatement : Prop :=
  FactorStatement → ∀ (n : ℕ) (d : Setup n) (D : ℕ → System) (hr : regular d.C D)
    (k : ℝ → ℝ), lipPair (wave k d.ω) →
    zeroLimit (size D (fun j i => (d.site D hr j i).cov k))

def BranchMeanCapStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (f g : V → ℂ) (r : ℝ),
    (∀ i, ‖f i‖ ≤ ‖g i‖ / 2 + r) →
    mean (fun i => ‖f i‖) ≤ mean (fun i => ‖g i‖) / 2 + r

def BranchSizeStatement : Prop :=
  ∀ (D : ℕ → System) (z : ∀ k, (D k).V → ℂ) (k : ℕ), 0 ≤ size D z k

def BranchRemoveStatement : Prop :=
  ∀ (f : ℕ → ℝ) (u : ℝ → ℕ → ℝ) (K : ℝ), (∀ k, 0 ≤ f k) →
    (∀ R, 0 < R → zeroLimit (u R)) →
    (∀ R, 0 < R → ∀ k, f k ≤ u R k / 2 + K / R) → zeroLimit f

def BranchLimitStatement : Prop :=
  ∀ (n : ℕ) (d : Setup n) (D : ℕ → System) (hr : regular d.C D)
    (ε : ℝ), 0 < ε → zeroLimit (d.S D hr ε)

def BranchTriangleStatement : Prop :=
  ∀ (ε c J K : ℝ) (A B S : ℂ), 0 < ε → 0 < c → ‖B‖ ≤ J →
    ‖S - A - (↑(ε*c) : ℂ) * B‖ ≤ K*ε^2 → estimates ε c J K A B S

def BranchAverageStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (ε c J K : ℝ) (A B S : V → ℂ),
    (∀ i, estimates ε c J K (A i) (B i) (S i)) →
    averages ε c J K (mean (fun i => ‖A i‖)) (mean (fun i => ‖B i‖))
      (mean (fun i => ‖S i‖))

def BranchConstantStatement : Prop :=
  ∀ (A : ℕ → ℝ) (S : ℝ → ℕ → ℝ) (c J K : ℝ), 0 < c → 0 ≤ J → 0 ≤ K →
    (∀ k, 0 ≤ A k) → (∀ ε, 0 < ε → zeroLimit (S ε)) →
    (∀ ε, 0 < ε → ∀ k, A k ≤ S ε k + ε*c*J + K*ε^2) → zeroLimit A

def BranchLinearStatement : Prop :=
  ∀ (A B : ℕ → ℝ) (S : ℝ → ℕ → ℝ) (c K : ℝ), 0 < c → 0 ≤ K →
    (∀ k, 0 ≤ B k) → zeroLimit A → (∀ ε, 0 < ε → zeroLimit (S ε)) →
    (∀ ε, 0 < ε → ∀ k, ε*c*B k ≤ S ε k + A k + K*ε^2) → zeroLimit B

def BranchExtractStatement : Prop :=
  ∀ (n : ℕ) (d : Setup n) (D : ℕ → System) (hr : regular d.C D),
    ∀ b, zeroLimit (d.T D hr b)

end Parisi
