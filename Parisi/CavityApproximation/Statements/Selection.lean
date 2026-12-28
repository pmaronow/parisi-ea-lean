module
public import Parisi.CavityApproximation.Statements.Kernel

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

def caFactor {C : ℝ} (p : Parameters) (n : ℕ) (B : Overlaps C → Fin n → CaVec n) : Prop :=
  ContinuousOn B {R | Gram R} ∧ ∀ R, Gram R → caRows (caCov p n R) (B R)

def caPair {m : ℕ} (i j : Fin m) (k : Fin 2) : Fin m := if k.val = 0 then i else j

def caRealizeStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n m : ℕ) (R : Overlaps C) (B : Fin n → CaVec m),
    caRows (caCov p n R) B → (iid (Fin m)).toMeasure.map (caAct B) = caKernel p n R

def caChooseFactorStatement : Prop :=
  NormalRealizationStatement → caCovarianceStatement →
    ∀ (p : Parameters) (C : ℝ) (n : ℕ), ∃ B : Overlaps C → Fin n → CaVec n, caFactor p n B

def caFactorsStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ), ∃ B : Overlaps C → Fin n → CaVec n, caFactor p n B

def caFixedPickStatement : Prop :=
  caRealizeStatement → caFactorsStatement →
    ∀ (p : Parameters) (C : ℝ) (m n : ℕ) (r : Fin n → Fin m) (e : Equiv.Perm ℕ),
      (∀ i, e i.val = (r i).val) → ∀ R : Overlaps C, Gram R →
        (caKernel p m R).map (caPick r) = caKernel p n (caRotate e R)

def caFixedNegStatement : Prop :=
  caRealizeStatement → caFactorsStatement →
    ∀ (p : Parameters) (C : ℝ) (n : ℕ) (R : Overlaps C), Gram R →
      (caKernel p n R).map (fun y => -y) = caKernel p n R

def caPushBindStatement : Prop :=
  ∀ (X Y Z : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : Law X) (k : X → Measure Y) (l : X → Measure Z) (f : Y → Z) (g : X → X),
    Measurable k → Measurable l → Measurable f → Measurable g →
    P.toMeasure.map g = P.toMeasure → (∀ᵐ x ∂P.toMeasure, (k x).map f = l (g x)) →
    (P.toMeasure.bind k).map f = P.toMeasure.bind l

def caSelectionStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)), GramLaw P →
    ∀ (m n : ℕ) (r : Fin n → Fin m) (e : Equiv.Perm ℕ), (∀ i, e i.val = (r i).val) →
      (caMix p P m).map (caPick r) = caMix p P n

def caNegationStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)), GramLaw P →
    ∀ n, (caMix p P n).map (fun y => -y) = caMix p P n

def caPairPermStatement : Prop :=
  ∀ (m : ℕ) (i j : Fin m), i ≠ j →
    ∃ e : Equiv.Perm ℕ, ∀ k : Fin 2, e k.val = (caPair i j k).val

def caPairsStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)), GramLaw P →
    ∀ (m : ℕ) (i j : Fin m), i ≠ j →
      (caMix p P m).map (caPick (caPair i j)) = caMix p P 2

def caPrefixStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)), GramLaw P →
    ∀ (m n : ℕ) (hnm : n ≤ m), (caMix p P m).map (caPick (Fin.castLE hnm)) = caMix p P n

end Parisi
