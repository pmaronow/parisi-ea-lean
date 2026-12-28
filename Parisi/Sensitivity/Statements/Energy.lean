module
public import Parisi.Sensitivity.Statements.Path

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Parisi
open Local Contracts

def sensBonds {V : Type} (a : Noise V) : Noise V :=
  Sum.elim (fun _ => 0) (fun e => a (Sum.inr e))

def sensEnergyAt {V : Type} [Fintype V] [DecidableEq V] (a : Noise V) : ℝ :=
  sensObs a (lin (sensBonds a))

def SensAffineStatement : Prop :=
  SensLinearIBPStatement →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (a d : Noise V), (∀ i, d (Sum.inl i) = 0) →
      ∀ s r : ℝ,
        sensEnergyAt (sensLine a d r) =
          sensObs (sensLine a d r) (lin (sensBonds (sensLine a d s))) +
          (r - s) * sensObs (sensLine a d r) (lin d)

def SensMovingDiffStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a d : Noise V), (∀ i, d (Sum.inl i) = 0) →
    ∀ s : ℝ, HasDerivAt (fun r => sensEnergyAt (sensLine a d r))
      (sensECov (sensLine a d s) (lin (sensBonds (sensLine a d s))) (lin d) +
        sensObs (sensLine a d s) (lin d)) s

def SensMovingDiffStepStatement : Prop :=
  SensFixedDiffStatement → SensLinearTestStatement → SensLinearIBPStatement →
    SensAffineStatement → SensMovingDiffStatement

def SensExplicitStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a d : Noise V), (∀ i, d (Sum.inl i) = 0) →
    |sensObs a (lin d)| ≤ Real.sqrt (sqNorm (sensBonds a)) * Real.sqrt (sqNorm d)

def SensExplicitStepStatement : Prop :=
  SensMagRegularStatement → SensLinearIBPStatement → SensExplicitStatement

def SensMoveScaleStatement : Prop :=
  ∀ (x y b M D : ℝ), b ≤ M →
    |x| ≤ Real.sqrt b * Real.sqrt D → |y| ≤ Real.sqrt b * Real.sqrt D →
    |x + y| ≤ 2 * Real.sqrt M * Real.sqrt D

def SensMovingBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a d : Noise V) (M : ℝ),
    (∀ i, d (Sum.inl i) = 0) →
    (∀ s ∈ Icc (0 : ℝ) 1, sqNorm (sensBonds (sensLine a d s)) ≤ M) →
    |sensEnergyAt (sensLine a d 1) - sensEnergyAt (sensLine a d 0)| ≤
      2 * Real.sqrt M * Real.sqrt (sqNorm d)

def sensLawSq {V : Type} (j : Features V) (G : Law (Spin V)) : ℝ :=
  (∫ σ, feature σ j ∂G.toMeasure) ^ 2

def SensLawSqStatement : Prop :=
  SensSignsStatement →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (j : Features V),
      Measurable (sensLawSq j) ∧ ∀ P : Ensemble V, Integrable (sensLawSq j) P.toMeasure

def SensRealizedStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V) (j : Features V),
    (∫ G, sensLawSq j G ∂(profileEnsemble p K).toMeasure) = sensQ (amplitudes p K) j

def SensRealizedStepStatement : Prop :=
  SensSignsStatement → SensFiniteLawStatement → SensLawSqStatement → SpinKernelStatement →
    SensRealizedStatement

def SensMultiplicityStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (e : Edge V),
    (∑ i : V, ∑ j : V, if s(i,j) = e.val then (1 : ℝ) else 0) = 2

def SensDoubleStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : V → V → ℝ) (g : Edge V → ℝ),
    (∀ i, F i i = 0) → (∀ i j (e : Edge V), e.val = s(i,j) → g e = F i j) →
    2 * ∑ e, g e = ∑ i, ∑ j, F i j

def SensDoubleStepStatement : Prop :=
  SensMultiplicityStatement → SensDoubleStatement

def SensEdgeValueStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), ValidProfile K →
    ∀ (i j : V) (e : Edge V), e.val = s(i,j) →
      amplitudes p K (Sum.inr e) ^ 2 = p.t * K i j

def SensEdgeQStatement : Prop :=
  SensRealizedStatement →
    ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V)
      (i j : V) (e : Edge V), e.val = s(i,j) →
      sensQ (amplitudes p K) (Sum.inr e) = pairQ p K i j

def SensNormEndStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (C : Radius) (K : Profile V),
    ValidProfile K → (∀ i, row K i ≤ C.val) →
    sqNorm (sensBonds (amplitudes p K)) ≤ p.t * C.val * Fintype.card V / 2

def SensNormEndStepStatement : Prop :=
  SensDoubleStatement → SensEdgeValueStatement → SensNormEndStatement

def SensNormSegmentStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a b : Noise V) (M : ℝ),
    sqNorm (sensBonds a) ≤ M → sqNorm (sensBonds b) ≤ M →
    ∀ s ∈ Icc (0 : ℝ) 1, sqNorm (sensBonds (sensLine a (b - a) s)) ≤ M

def SensEnergySumStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Profile V), ValidProfile K →
    2 * sensEnergyAt (amplitudes p K) =
      ∑ i, ∑ j, p.t * K i j * (1 - pairQ p K i j)

def SensEnergySumStepStatement : Prop :=
  SensDoubleStatement → SensEdgeValueStatement → SensEdgeQStatement → SensRealizedStatement →
    SensLinearIBPStatement → SensEnergySumStatement

def SensEnergyEndStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (C : Radius) (K : Profile V), ValidProfile K → (∀ i, row K i ≤ C.val) →
    sensEnergyAt (amplitudes p K) = 2 * Fintype.card V * correction p K

def SensEnergyEndStepStatement : Prop :=
  SensEnergySumStatement → ProfileStatement → SensEnergyEndStatement

def SensEnergyScaleStatement : Prop :=
  ∀ (N t C D x y : ℝ), 0 < N → 0 < t → 1 ≤ C → 0 ≤ D →
    |2 * N * y - 2 * N * x| ≤ 2 * Real.sqrt (t * C * N / 2) * Real.sqrt D →
    |y - x| ≤ Real.sqrt (t * C * D / (2 * N))

end Parisi
