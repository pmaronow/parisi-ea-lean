module
public import Parisi.Typical.Statements.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal
namespace Parisi
open Local Contracts

namespace Typical

abbrev Upper (n : ℕ) := Pairs n → Signed

def upper (n : ℕ) (R : Arr) : Upper n := fun i => R i.val.1.val i.val.2.val

def extendTest {n : ℕ} (g : C(Upper n, ℝ)) : Test n :=
  fun x => g (fun i => signed (x i))

def old {c : ℝ} {n : ℕ} (g : C(Upper n, ℝ)) (R : Overlaps c) : ℝ :=
  readOff (extendTest g) (fun i j => (R i j).val)

def wave {c : ℝ} (p : Parameters) (n : ℕ) (ω : ℝ) (R : Overlaps c) : ℂ :=
  n * fourier p ω (R 0 n).val - ∑ j ∈ Finset.Ico 1 n, fourier p ω (R 0 j).val

def cov {X : Type} [MeasurableSpace X] (P : Law X) (G : X → ℝ) (H : X → ℂ) : ℂ :=
  ∫ x, (↑(G x - ∫ y, G y ∂P.toMeasure) : ℂ) * H x ∂P.toMeasure

def character (p : Parameters) (ω : ℝ) : C(Signed, ℂ) :=
  ⟨fun x => fourier p ω x.val, by unfold fourier; fun_prop⟩

def contrast (n : ℕ) (h : C(Signed, ℂ)) (R : Arr) : ℂ :=
  n * h (R 0 n) - ∑ j ∈ Finset.Ico 1 n, h (R 0 j)

def upperMean (P : Law Arr) {n : ℕ} (g : C(Upper n, ℝ)) : ℝ :=
  ∫ R, g (upper n R) ∂P.toMeasure

def centered (P : Law Arr) {n : ℕ} (g : C(Upper n, ℝ)) (h : C(Signed, ℂ)) : ℂ :=
  cov P (fun R => g (upper n R)) (contrast n h)

def tested (p : Parameters) (P Q : Law Arr) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ g : C(Upper n, ℝ), (∃ K : ℝ≥0, LipschitzWith K g) →
    upperMean P g = upperMean Q g ∧ ∀ ω, centered Q g (character p ω) = 0

end Typical
open Typical

def TypicalLipschitzStatement : Prop :=
  ∀ (n : ℕ) (g : C(Upper n, ℝ)) (K : ℝ≥0), LipschitzWith K g →
    lip K (extendTest g)

def TypicalCylindersStatement : Prop :=
  ∀ (c : ℝ) (p : Parameters) (n : ℕ) (g : C(Upper n, ℝ)) (ω : ℝ),
    Continuous (old (c := c) g) ∧ Continuous (wave (c := c) p n ω)

def TypicalCovExpandStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    (P : Law X) (G : X → ℝ) (H : X → ℂ), Continuous G → Continuous H →
    cov P G H = (∫ x, (G x : ℂ) * H x ∂P.toMeasure) -
      (↑(∫ x, G x ∂P.toMeasure) : ℂ) * (∫ x, H x ∂P.toMeasure)

def TypicalWeakComplexStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    (H : X → ℂ), Continuous H →
    Continuous (fun P : Law X => ∫ x, H x ∂P.toMeasure)

def TypicalCovWeakStatement : Prop :=
  ∀ (c : ℝ) (G : Overlaps c → ℝ) (H : Overlaps c → ℂ), Continuous G → Continuous H →
    Continuous (fun P : Law (Overlaps c) => cov P G H)

def TypicalDefectsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (n : ℕ) (g : C(Upper n, ℝ)) (ω : ℝ),
    Continuous (fun x : Cloud C =>
      |lawMean x.1 (extendTest g) - lawMean x.2 (extendTest g)|) ∧
    Continuous (fun x : Cloud C => ‖ggError p x.2 (extendTest g) ω‖)

def TypicalAmbientStatement : Prop :=
  RegressionStatement → ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
    regular C D → vanishes p C D Θ → ∀ x ∈ Θ.toMeasure.support,
    ∀ (n : ℕ), 2 ≤ n → ∀ g : C(Upper n, ℝ), (∃ K : ℝ≥0, LipschitzWith K g) →
      lawMean x.1 (extendTest g) = lawMean x.2 (extendTest g) ∧
      ∀ ω, ggError p x.2 (extendTest g) ω = 0

def TypicalPullMeanStatement : Prop :=
  ∀ (C : Radius) (P : Law Arr) (n : ℕ) (g : C(Upper n, ℝ)),
    Continuous (enclose C) → (∀ R : Arr, ∀ i j, (enclose C R i j).val = (R i j).val) →
    Continuous (old (c := C.val) g) →
    (∀ R : Arr, old g (enclose C R) = g (upper n R)) ∧
      lawMean (P.map (enclose C)) (extendTest g) = upperMean P g

def TypicalPullErrorStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (P : Law Arr) (n : ℕ) (g : C(Upper n, ℝ)) (ω : ℝ),
    Continuous (enclose C) → (∀ R : Arr, ∀ i j, (enclose C R i j).val = (R i j).val) →
    Continuous (old (c := C.val) g) → Continuous (wave (c := C.val) p n ω) →
    (∀ R : Arr, old g (enclose C R) = g (upper n R)) →
    lawMean (P.map (enclose C)) (extendTest g) = upperMean P g →
    ggError p (P.map (enclose C)) (extendTest g) ω = centered P g (character p ω)

def TypicalPullStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (P Q : Law Arr),
    (∀ (n : ℕ), 2 ≤ n → ∀ g : C(Upper n, ℝ), (∃ K : ℝ≥0, LipschitzWith K g) →
      lawMean (P.map (enclose C)) (extendTest g) = lawMean (Q.map (enclose C)) (extendTest g) ∧
      ∀ ω, ggError p (Q.map (enclose C)) (extendTest g) ω = 0) →
    tested p P Q

def TypicalRegressionLimitStatement : Prop :=
  RegressionStatement → ProfileStatement → WeakLawsStatement →
    ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
      regular C D → limit p C D Θ →
      ∀ x ∈ Θ.toMeasure.support, unitGram (reduced x.1) ∧ unitGram (reduced x.2) ∧
        x.1 = (reduced x.1).map (enclose C) ∧ x.2 = (reduced x.2).map (enclose C) ∧
        tested p (reduced x.1) (reduced x.2)

end Parisi
