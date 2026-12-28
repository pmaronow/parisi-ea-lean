module
public import Parisi.Core.Base

@[expose] public section
open MeasureTheory

namespace Parisi

def spinKernelPartitionMeasStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (H : Ω → Spin V → ℝ), (∀ σ, Measurable fun ω => H ω σ) →
    Measurable (fun ω => partition (H ω))

def spinKernelLawMeasStatement : Prop :=
  ∀ (X Ω : Type) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω] (G : Ω → Law X),
    (∀ x, Measurable fun ω => (G ω).toMeasure.real {x}) → Measurable G

def spinKernelMapStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (j : X → Y),
    Measurable j → Measurable (fun G : Law X => G.map j)

def spinKernelRealizedStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (K : SpinKernel V Ω), (∀ σ, Measurable fun ω => K.hamiltonian ω σ) →
    Measurable K.realized

def spinKernelMeasStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (K : SpinKernel V Ω), (∀ σ, Measurable fun ω => K.hamiltonian ω σ) →
    Measurable K.realized ∧ ∀ B, Measurable (K.conditionPlus B)

def spinKernelEnergyStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (σ : Spin (Torus d L)),
    Measurable (fun ω => energy p ω σ)

def spinKernelPullStatement : Prop :=
  ∀ (I J X : Type) [MeasurableSpace X] (f : I → J),
    Measurable (fun g : J → X => g ∘ f)

def spinKernelGibbsStatement : Prop :=
  ∀ p d L, Measurable (gibbs (d := d) (L := L) p)

def spinKernelPeriodicStatement : Prop :=
  ∀ p d L, Measurable (gibbs (d := d) (L := L) p) ∧
    Measurable (fun ω : Disorder d (Torus d L) =>
      (ω ∘ reduceSide L, (gibbs p ω).map fun σ => σ ∘ reduceSide L))

end Parisi
