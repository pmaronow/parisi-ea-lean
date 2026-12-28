module
public import Parisi.Local.Profile

@[expose] public section
noncomputable section
namespace Parisi
open Local MeasureTheory

def permBonds {V : Type} (p : Parameters) (K : Profile V) (e : Edge V) : ℝ :=
  p.t * edgeEntry K e

def PermPairTestStatement : Prop :=
  ∀ (V : Type) [Fintype V] (i j : V) (G : Law (Spin V)),
    Integrable (fun σ : Spin V => sign (σ i) * sign (σ j)) G.toMeasure ∧
    twoPoint G i j = twoPoint G j i ∧ twoPoint G i i = 1 ∧ twoPoint G i j ^ 2 ≤ 1

def PermPairMeasurableStatement : Prop :=
  ∀ (V : Type) [Fintype V] (i j : V), Measurable (fun G : Law (Spin V) => twoPoint G i j ^ 2)

def PermRealizedStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    Measurable (profileKernel p K).realized

def PermSpinSumStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
      (z : Noise V) (e : Edge V) (i j : V), e.val = Sym2.mk i j →
    twoPoint ((profileKernel p K).realized z) i j =
      ∑ σ, spinWeight (amplitudes p K) z σ * edgeSign σ e

def PermPairIntegralStatement : Prop :=
  ∀ (V : Type) [Fintype V] (P : Ensemble V) (i j : V),
    Integrable (fun G => twoPoint G i j ^ 2) P.toMeasure ∧
    (∫ G, twoPoint G i j ^ 2 ∂P.toMeasure) = (∫ G, twoPoint G j i ^ 2 ∂P.toMeasure) ∧
    (∫ G, twoPoint G i i ^ 2 ∂P.toMeasure) = 1 ∧
    0 ≤ (∫ G, twoPoint G i j ^ 2 ∂P.toMeasure) ∧ (∫ G, twoPoint G i j ^ 2 ∂P.toMeasure) ≤ 1

def PermPairFactsStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V),
    Measurable (profileKernel p K).realized ∧
    (∀ i j, pairQ p K i j = pairQ p K j i) ∧ (∀ i, pairQ p K i i = 1) ∧
    ∀ i j, 0 ≤ pairQ p K i j ∧ pairQ p K i j ≤ 1

def PermEdgeMomentStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
      (e : Edge V) (i j : V), e.val = Sym2.mk i j →
    Integrable (fun z => (∑ σ, spinWeight (amplitudes p K) z σ * edgeSign σ e) ^ 2)
      (iid (Features V)).toMeasure ∧
    edgeMoment (fun _ : V => p.γ) (permBonds p K) e = pairQ p K i j

end Parisi
