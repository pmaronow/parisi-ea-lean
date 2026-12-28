module

public import Parisi.PeriodicApproximation.Statements.Cylinders
public import Parisi.PeriodicApproximation.Statements.Witness
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts Main

def PaUnitCylinder {d : Dim} (W : Finset (Lattice d)) (g : Spin (Lattice d) → ℝ) : Prop :=
  Continuous g ∧ (∀ s t, (∀ x ∈ W, s x = t x) → g s = g t) ∧ ∀ s, ‖g s‖ ≤ 1

def PaSpinCylindersStatement : Prop :=
  ∀ (d : Dim) (x y : Lattice d),
    PaUnitCylinder {x,y} (fun s => sign (s x)) ∧
    PaUnitCylinder {x,y} (fun s => sign (s y)) ∧
    PaUnitCylinder {x,y} (fun s => sign (s x) * sign (s y))

def PaPairTestsStatement : Prop :=
  WeakLawsStatement → ∀ (d : Dim) (x y : Lattice d),
    ∃ H K : BoundedContinuousFunction (Law (Spin (Lattice d))) ℝ,
      ∀ G, H G = twoPoint G x y ^ 2 ∧ K G = truncated G x y ^ 2

def PaSpinPullbackStatement : Prop :=
  ∀ (d : Dim) (L : Side) (G : Law (Spin (Torus d L))),
    Measurable (paRepeat (d := d) L) →
    ∀ g : Spin (Lattice d) → ℝ, Continuous g →
      Integrable g (G.map (paRepeat L)).toMeasure ∧
      Integrable (fun s => g (paRepeat L s)) G.toMeasure ∧
      (∫ t, g t ∂(G.map (paRepeat L)).toMeasure) = ∫ s, g (paRepeat L s) ∂G.toMeasure

def PaPairMapStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x y : Lattice d) (G : Law (Spin (Torus d L))),
    twoPoint (G.map (paRepeat L)) x y = twoPoint G (reduceSide L x) (reduceSide L y) ∧
    truncated (G.map (paRepeat L)) x y = truncated G (reduceSide L x) (reduceSide L y)

def PaNearStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (r : ℝ) (x y : Lattice d),
    Near latticeDist r x y →
    ∀ᶠ L : Side in atTop, Near torusDist r (reduceSide L x) (reduceSide L y)

def PaPairLimitsStatement : Prop :=
  SpinKernelStatement → WeakLawsStatement →
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    ∃ L : ℕ → Side, StrictMono L ∧ Tendsto L atTop atTop ∧
      ∀ x y : Lattice d,
        Tendsto (fun n => ∫ G, twoPoint G (reduceSide (L n) x) (reduceSide (L n) y) ^ 2
          ∂(finite p d (L n)).toMeasure) atTop
          (𝓝 (∫ G, twoPoint G x y ^ 2 ∂(infinite P).toMeasure)) ∧
        Tendsto (fun n => corrSq (finite p d (L n)) (reduceSide (L n) x) (reduceSide (L n) y))
          atTop (𝓝 (corrSq (infinite P) x y))

def PaPairsStatement : Prop :=
  GeometryStatement → SpinKernelStatement → WeakLawsStatement →
  ∀ (p : Parameters) (a ε : ℝ) (d : Dim),
    FinitePairControl p a ε d → InfinitePairControl p a ε d

end Parisi
