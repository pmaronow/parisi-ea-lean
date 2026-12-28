module
public import Parisi.CavityApproximation.Statements.Selection

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

def caHead {m j : ℕ} (hjm : j ≤ m) (h : ℝ) (y : CaVec m) : ℝ :=
  caM h (caPick (Fin.castLE hjm) y)

def caProduct {m : ℕ} (h : ℝ) (i j : Fin m) (y : CaVec m) : ℝ :=
  caU h (y i) * caU h (y j)

def caA (ν : Measure (CaVec 2)) (h : ℝ) : ℝ := ∫ y, caProduct h 0 0 y ∂ν
def caB (ν : Measure (CaVec 2)) (h : ℝ) : ℝ := ∫ y, caProduct h 0 1 y ∂ν

def caCell (A B : ℝ) (i j : ℕ) : ℝ := B + if i = j then A-B else 0

def caTable {m : ℕ} (μ : Measure (CaVec m)) (h A B : ℝ) : Prop :=
  ∀ i j : Fin m, Integrable (caProduct h i j) μ ∧
    (∫ y, caProduct h i j y ∂μ) = caCell A B i.val j.val

def caProdIntStatement : Prop :=
  ∀ (m : ℕ) (μ : Measure (CaVec m)) (h K : ℝ), caCoord μ h K →
    ∀ i j : Fin m, Integrable (caProduct h i j) μ

def caPairValuesStatement : Prop :=
  caProdIntStatement → ∀ (m : ℕ), 1 < m → ∀ (μ : Measure (CaVec m))
    (ν : Measure (CaVec 2)) (h K : ℝ), caCoord μ h K → caCoord ν h K →
    (∀ i j : Fin m, i ≠ j → μ.map (caPick (caPair i j)) = ν) →
    caTable μ h (caA ν h) (caB ν h) ∧ caA ν h ≤ K ∧ 0 ≤ caB ν h

def caCellCountStatement : Prop :=
  ∀ (j k : ℕ), 0 < j → j ≤ k → ∀ A B : ℝ,
    caAvg (fun i : Fin j => caAvg (fun l : Fin k => caCell A B i.val l.val)) =
      B + (A-B)/k

def caProductAvgStatement : Prop :=
  ∀ (m j k : ℕ) (hj : j ≤ m) (hk : k ≤ m) (h : ℝ) (y : CaVec m),
    caHead hj h y * caHead hk h y =
      caAvg (fun i : Fin j => caAvg (fun l : Fin k =>
        caProduct h (Fin.castLE hj i) (Fin.castLE hk l) y))

def caAvgIntegralStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (n : ℕ) (f : Fin n → X → ℝ),
    (∀ i, Integrable (f i) μ) →
    Integrable (fun x => caAvg (fun i => f i x)) μ ∧
    (∫ x, caAvg (fun i => f i x) ∂μ) = caAvg (fun i => ∫ x, f i x ∂μ)

def caMixedStatement : Prop :=
  caProductAvgStatement → caAvgIntegralStatement → caCellCountStatement →
    ∀ (m : ℕ) (μ : Measure (CaVec m)) (h A B : ℝ), caTable μ h A B →
    ∀ (j k : ℕ) (hj : j ≤ m) (hk : k ≤ m), 0 < j → j ≤ k →
    Integrable (fun y => caHead hj h y * caHead hk h y) μ ∧
    (∫ y, caHead hj h y * caHead hk h y ∂μ) = B + (A-B)/k

def caExpandSqStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ),
    Integrable (fun y => f y * f y) μ → Integrable (fun y => f y * g y) μ →
    Integrable (fun y => g y * g y) μ →
    Integrable (fun y => (f y - g y)^2) μ ∧
    (∫ y, (f y - g y)^2 ∂μ) =
      (∫ y, f y * f y ∂μ) - 2 * (∫ y, f y * g y ∂μ) + (∫ y, g y * g y ∂μ)

def caSquareArithStatement : Prop :=
  ∀ (n m : ℕ), 0 < n → n ≤ m → ∀ A B K : ℝ, A ≤ K → 0 ≤ B → 0 ≤ K →
    (B + (A-B)/n) - 2 * (B + (A-B)/m) + (B + (A-B)/m) =
      (1/(n : ℝ) - 1/(m : ℝ)) * (A-B) ∧
    (1/(n : ℝ) - 1/(m : ℝ)) * (A-B) ≤ K/n

def caSquareCombineStatement : Prop :=
  caExpandSqStatement → caSquareArithStatement →
    ∀ (m n : ℕ) (hnm : n ≤ m) (μ : Measure (CaVec m)) (h A B K : ℝ),
    0 < n → A ≤ K → 0 ≤ B → 0 ≤ K →
    (∀ (j k : ℕ) (hj : j ≤ m) (hk : k ≤ m), 0 < j → j ≤ k →
      Integrable (fun y => caHead hj h y * caHead hk h y) μ ∧
      (∫ y, caHead hj h y * caHead hk h y ∂μ) = B + (A-B)/k) →
    caSq μ (fun y => caHead hnm h y - caM h y) (K/n) ∧
    (∫ y, (caHead hnm h y - caM h y)^2 ∂μ) = (1/(n : ℝ) - 1/(m : ℝ)) * (A-B)

def caSquareStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    ∀ (m n : ℕ), 0 < n → ∀ hnm : n < m, ∀ h,
    caSq (caMix p P m) (fun y => caHead hnm.le h y - caM h y) (caK (p.t*C)/n) ∧
    (∫ y, (caHead hnm.le h y - caM h y)^2 ∂caMix p P m) =
      (1/(n : ℝ) - 1/(m : ℝ)) * (caA (caMix p P 2) h - caB (caMix p P 2) h)

end Parisi
