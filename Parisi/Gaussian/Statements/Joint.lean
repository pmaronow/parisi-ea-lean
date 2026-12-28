module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

def GaussianLinSymmetryStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a b : I → ℝ), lin a b = lin b a

def GaussianLinComposeStatement : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K] (A : K → I → ℝ) (u : K → ℝ),
    lin u ∘ (fun z k => lin (A k) z) = lin (fun i => lin u (fun k => A k i))

def GaussianGramVarianceStatement : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K] (A : K → I → ℝ) (u : K → ℝ),
    sqNorm (fun i => lin u (fun k => A k i)) =
      lin u (fun k => lin u (fun l => lin (A l) (A k)))

def GaussianVectorMeasurableStatement : Prop :=
  ∀ (I K : Type) [Fintype I] (A : K → I → ℝ), Measurable (fun z k => lin (A k) z)

def GaussianProjectedLawStatement : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K] (A : K → I → ℝ),
    Measurable (fun z k => lin (A k) z) ∧
    ∀ u : K → ℝ, Measurable (lin u) ∧
      ((iid I).map (fun z k => lin (A k) z)).toMeasure.map (lin u) =
        gaussianReal 0 (lin u (fun k => lin u (fun l => lin (A l) (A k)))).toNNReal

def GaussianDualRowsStatement : Prop :=
  ∀ (K : Type) [Fintype K] (L : (K → ℝ) →L[ℝ] ℝ), ∃ u : K → ℝ, ⇑L = lin u

def GaussianLawExtStatement : Prop :=
  ∀ (K : Type) [Fintype K] (P Q : Law (K → ℝ)),
    (∀ u : K → ℝ, Measurable (lin u) ∧ P.toMeasure.map (lin u) = Q.toMeasure.map (lin u)) →
    P = Q

def GaussianJointImageStatement : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
      (A : K → I → ℝ) (B : K → J → ℝ), (∀ i j, lin (A i) (A j) = lin (B i) (B j)) →
    Measurable (fun z i => lin (A i) z) ∧ Measurable (fun z i => lin (B i) z) ∧
    (iid I).map (fun z i => lin (A i) z) = (iid J).map (fun z i => lin (B i) z)

end Parisi
