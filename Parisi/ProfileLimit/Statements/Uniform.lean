module
public import Parisi.ProfileLimit.Statements.Translation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Local

def plimTori (L : Dim → Side) (hv : ∀ d, ValidProfile (torusK d (L d))) :
    ℕ → System := fun k =>
  ⟨Torus k.succPNat (L k.succPNat), inferInstance, inferInstance, inferInstance,
    torusK k.succPNat (L k.succPNat), hv k.succPNat⟩

def plimCardLimitStatement : Prop :=
  ∀ L : Dim → Side, (∀ d, Fintype.card (Torus d (L d)) = (L d).val ^ d.val) →
    Tendsto (fun k : ℕ => Fintype.card (Torus k.succPNat (L k.succPNat))) atTop atTop

def plimThinLimitStatement : Prop :=
  Tendsto (fun k : ℕ => 1 / (2 * (k.succPNat.val : ℝ))) atTop (𝓝 0)

def plimStatisticsStatement : Prop :=
  ∀ (d : Dim) (L : Side),
    (∀ i, row (torusK d L) i = 1) ∧ defect (torusK d L) = 0 ∧
    thin (torusK d L) = 1 / (2 * (d.val : ℝ))

def plimRegularToriStatement : Prop :=
  ∀ (L : Dim → Side) (hv : ∀ d, ValidProfile (torusK d (L d))),
    regular plimUnit (plimTori L hv)

def plimZeroBlockStatement : Prop :=
  ∀ (V : Type) (P : Ensemble V) (A : Window V) (Q : Law Arr) (F : C(Block 1 0, ℝ)),
    average P (fun σ => F (block 0 (window A σ))) = lawTest F Q

def plimSelectedNatStatement : Prop :=
  ∀ (p : Parameters) (n : ℕ), 0 < n → ∀ (F : C(Block 1 n, ℝ))
    (L : Dim → Side) (x : ∀ d, Torus d (L d)),
      Tendsto (fun k : ℕ => plimExpectation p F k.succPNat (L k.succPNat) (x k.succPNat))
        atTop (𝓝 (lawTest F (rpc (parisiMeasure p))))

def plimSelectedStatement : Prop :=
  ∀ (p : Parameters) (n : ℕ) (F : C(Block 1 n, ℝ))
    (L : Dim → Side) (x : ∀ d, Torus d (L d)),
      Tendsto (fun d => plimExpectation p F d (L d) (x d))
        atTop (𝓝 (lawTest F (rpc (parisiMeasure p))))

def plimDependentSelectionStatement : Prop :=
  ∀ (I : Dim → Type) (r : ∀ d, I d → ℝ) (b : ℝ), (∀ d, Nonempty (I d)) →
    (∀ i : ∀ d, I d, Tendsto (fun d => r d (i d)) atTop (𝓝 b)) →
    ∀ y : Dim → ℝ, (∀ᶠ d in atTop, ∃ i, y d = r d i) → Tendsto y atTop (𝓝 b)

end Parisi
