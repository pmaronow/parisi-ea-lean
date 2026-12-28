module
public import Parisi.PinProducts.Statements.Identity
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Parisi
open Spatial

def PP.size (b m : ℕ) (D : ℝ) := (b : ℝ)^3 + ((b : ℝ)^2 + m) * D

def PPCancelStatement : Prop :=
  ∀ (k : ℕ) (R x y a b N : ℝ), 1 ≤ R →
    a = (-1:ℝ)^k * (k.factorial : ℝ) * R * x →
    b = (-1:ℝ)^k * (k.factorial : ℝ) * R * y →
    |a - b| ≤ N → |y - x| ≤ N

def PPBudgetStatement : Prop :=
  ∀ (A K D : ℝ) (b m r : ℕ) (N : ℝ), 0 < A → 0 < K → 1 ≤ D →
    r ≤ b^2 + m → N ≤ Real.exp (K * (r : ℝ) * D) →
    N * Real.exp (A * (b : ℝ)^3 - D^2) ≤ Real.exp ((A + K) * PP.size b m D - D^2)

def PPRestoreCostStatement : Prop :=
  ∀ (H D : ℝ) (b k m : ℕ), 0 < H → 1 ≤ D → k ≤ b →
    H * ((k+1 : ℕ) : ℝ)^2 * b * Real.exp (-D^5) ≤
      4 * H * PP.size b m D * Real.exp (-D^2)

def PPFitStatement : Prop :=
  ∀ (C H X D x y z : ℝ), 0 < C → 0 < H → 0 ≤ X →
    |x - y| ≤ Real.exp (C * X - D^2) →
    |z - y| ≤ 4 * H * X * Real.exp (-D^2) →
    |x - z| ≤ Real.exp ((C + 4*H) * X - D^2)

def PPRemovalUseStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (H : ℝ) (B : Finset (Torus d L))
    (k : ℕ) (F : Test d L), removalBound p H d L →
    Measurable (Function.uncurry (fun _ : Noise (Torus d L) => F)) → First (k+1) F →
    envelope (k+1) (fun _ => F) = (fun _ => 1) →
    expect p .original B F = samples p .original B B (fun _ => F) ∧
    |expect p .auxiliary B F - samples p .auxiliary B B (fun _ => F)| ≤
      H * ((k+1 : ℕ) : ℝ)^2 * B.card * kappa d

def PPModifiedStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : Dim in atTop,
    1 ≤ Real.log d.val ∧ ∀ (L : Side) (B : Finset (Torus d L)),
    (B.card : ℝ) ≤ Real.sqrt (Real.log d.val) →
    ∀ (k : ℕ) (S T : Fin k → Finset (Torus d L)) (last : Finset (Torus d L)),
    Blocks B S T →
    |samples p .original B B (fun _ => PP.chars T last) -
      samples p .auxiliary B B (fun _ => PP.chars T last)| ≤
      Real.exp (C * PP.size B.card (∑ j, (T j).card) (Real.log d.val) - (Real.log d.val)^2)

def PPFinishStatement : Prop :=
  PPIdentityStatement → Contracts.PinCoefficientsStatement →
  Contracts.PinRemovalStatement → Contracts.PinProductsStatement

end Parisi
