module
public import Parisi.AuxLevel.Statements.Targets

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial

def ALThresholdStatement : Prop :=
  ∀ᶠ d : Dim in atTop, (20 : ℝ) ≤ Real.log d.val

def ALCeilingStatement : Prop :=
  ∀ d : Dim, 20 ≤ Real.log d.val → levels d = ⌈(kappa d)⁻¹⌉₊ →
    1 ≤ depth d ∧ (kappa d)⁻¹ ≤ (levels d : ℝ) ∧
    (levels d : ℝ) ≤ 2 * (kappa d)⁻¹ ∧ (kappa d)^2 / 2 ≤ delta d

def ALRankCostStatement : Prop :=
  ∀ (d : Dim) (L : Side), (levels d : ℝ) ≤ 2 * (kappa d)⁻¹ →
    (kappa d)^2 / 2 ≤ delta d →
    rho d L ≤ 2 * Real.exp (-(Real.log d.val)^6 / 2) →
    alErr d L ≤ 8 * Real.exp (2 * (Real.log d.val)^5 - (Real.log d.val)^6 / 4)

def ALAbsorbStatement : Prop :=
  ∀ (b r h : ℝ), 20 ≤ b → (Real.exp (-(b^5)))⁻¹ ≤ r →
    h ≤ 8 * Real.exp (2 * b^5 - b^6 / 4) →
    3 / r + 5 * h ≤ Real.exp (-(b^5) / 2)

def ALLeafOneStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    leafMean p 1 (fun (_ : Noise (Torus d L)) _ _ => 1) = 1

end Parisi
