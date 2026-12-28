module
public import Parisi.RetentionIdentity.Statements.Finite

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local

def riEdgeEquivStatement : Prop :=
  ∀ (V W : Type) (e : V ≃ W), ∃ d : Edge V ≃ Edge W,
    ∀ b, (d b).val = Sym2.map e b.val

def riColumnsStatement : Prop :=
  ∀ (V W : Type) (e : V ≃ W), ∃ d : Features V ≃ Features W,
    (∀ (p : Parameters) (K : Profile W) b,
      amplitudes p (fun i j => K (e i) (e j)) b = amplitudes p K (d b)) ∧
    (∀ (σ : Spin W) b, feature (σ ∘ e) b = feature σ (d b))

def riColumnStepStatement : Prop :=
  riEdgeEquivStatement → riColumnsStatement

def riNoiseStatement : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (d : I ≃ J),
    MeasurePreserving (fun z : J → ℝ => z ∘ d) (iid J).toMeasure (iid I).toMeasure

def riPartitionStatement : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (p : Parameters) (e : V ≃ W) (K : Profile W), ∃ d : Features V ≃ Features W,
    ∀ z : Noise W, partition (profileEnergy p (fun i j => K (e i) (e j)) (z ∘ d)) =
      partition (profileEnergy p K z)

def riPartitionStepStatement : Prop :=
  riColumnsStatement → riPartitionStatement

def riTransportStatement : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (p : Parameters) (e : V ≃ W) (K : Profile W),
    riD p (fun i j => K (e i) (e j)) = riD p K

def riErasedStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (a : ℝ) (s : Finset V) (i : s),
    riD p (retained K a (s.erase i.val)) = riD p (cavityProfile (retained K a s) i)

def riErasedStepStatement : Prop :=
  riTransportStatement → riErasedStatement

def riFullStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    riD p (retained K 1 Finset.univ) = riD p K

def riRelabelStatement : Prop :=
  riErasedStatement ∧ riFullStatement

end Parisi
