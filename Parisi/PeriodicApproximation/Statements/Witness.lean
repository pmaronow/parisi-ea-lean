module

public import Parisi.PeriodicApproximation.Statements.Projection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts

def PaMarginalStatement : Prop :=
  SpinKernelStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    Measurable (paRepeat (d := d) L) →
    Measurable (fun G : Law (Spin (Torus d L)) => G.map (paRepeat L)) ∧
    (periodicLaw p d L).toMeasure.map Prod.snd =
      (finite p d L).toMeasure.map (fun G => G.map (paRepeat L))

def PaStateIntegralStatement : Prop :=
  WeakLawsStatement → ∀ (d : Dim) (X : Type) [MeasurableSpace X] (Q : Law X)
    (T : X → Law (Spin (Lattice d))), Measurable T →
    ∀ H : BoundedContinuousFunction (Law (Spin (Lattice d))) ℝ,
      Measurable H ∧ Integrable H (Q.toMeasure.map T) ∧
      Integrable (fun x => H (T x)) Q.toMeasure ∧
      (∫ G, H G ∂Q.toMeasure.map T) = ∫ x, H (T x) ∂Q.toMeasure

def PaFiniteTestStatement : Prop :=
  SpinKernelStatement → WeakLawsStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side)
    (H : BoundedContinuousFunction (Law (Spin (Lattice d))) ℝ),
    (∫ z, H z.2 ∂(periodicLaw p d L).toMeasure) =
    ∫ G, H (G.map (paRepeat L)) ∂(finite p d L).toMeasure

def PaSideTopStatement : Prop :=
  ∀ L : ℕ → Side, StrictMono L → Tendsto L atTop atTop

def PaWitnessStatement : Prop :=
  SpinKernelStatement → WeakLawsStatement →
  ∀ (p : Parameters) (d : Dim) (P : Periodic p d),
    ∃ L : ℕ → Side, StrictMono L ∧ Tendsto L atTop atTop ∧
      ∀ H : BoundedContinuousFunction (Law (Spin (Lattice d))) ℝ,
        Tendsto (fun n => ∫ G, H (G.map (paRepeat (L n))) ∂(finite p d (L n)).toMeasure)
          atTop (𝓝 (∫ G, H G ∂(infinite P).toMeasure))

end Parisi
