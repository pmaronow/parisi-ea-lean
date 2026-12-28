module
public import Parisi.NearFull.Statements.Increment
public import Parisi.NearFull.Statements.Selection
public import Parisi.NearFull.Statements.Cost

@[expose] public section
noncomputable section
open Filter Topology
namespace Parisi
open Local Contracts

def nfRegularStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (α : ℕ → ℝ)
    (s : ∀ n, Finset (D n).V), regular C D → nfSelected p D α s →
    let B := fun n => restored (D n).K (α n) (s n)
    ∃ h : ∀ n, ValidProfile (B n), regular (nfRadius C) (changed D B h)

def nfRestoredLimitStatement : Prop :=
  ProfileStatement → SpinKernelStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (α : ℕ → ℝ)
    (s : ∀ n, Finset (D n).V), regular C D → nfSelected p D α s →
    Tendsto (fun n => increment p (restored (D n).K (α n) (s n))) atTop (𝓝 (optimum p))

def nfRestoreStatement : Prop :=
  ProfileStatement → SpinKernelStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (α : ℕ → ℝ)
    (s : ∀ n, Finset (D n).V), regular C D → nfSelected p D α s →
    let B := fun n => restored (D n).K (α n) (s n)
    ∃ (h : ∀ n, ValidProfile (B n)) (C' : Radius),
      C'.val = 2 * C.val ∧ regular C' (changed D B h) ∧ closeCost p D B ∧
      Tendsto (fun n => increment p (B n)) atTop (𝓝 (optimum p))

end Parisi
