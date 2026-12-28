module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

open MeasureTheory

private theorem entry_eval_continuous (j : ℕ) :
    Continuous (fun q : C(Signed, ℂ) × Arr => q.1 (q.2 0 j)) := by
  have hpt : Continuous (fun q : C(Signed, ℂ) × Arr => q.2 0 j) :=
    (continuous_apply j).comp ((continuous_apply 0).comp continuous_snd)
  exact continuous_eval.comp (continuous_fst.prodMk hpt)

private theorem contrast_joint_continuous (n : ℕ) :
    Continuous (fun q : C(Signed, ℂ) × Arr => contrast n q.1 q.2) := by
  unfold contrast
  refine Continuous.sub (continuous_const.mul (entry_eval_continuous n)) ?_
  exact continuous_finsetSum (Finset.Ico 1 n) fun j _ => entry_eval_continuous j

private theorem upper_eval_continuous (n : ℕ) (hU : Continuous (upper n)) :
    Continuous (fun q : C(Upper n, ℝ) × Arr => q.1 (upper n q.2)) :=
  continuous_eval.comp (continuous_fst.prodMk (hU.comp continuous_snd))

private theorem integrand_continuous (n : ℕ) (P : Law Arr) (hU : Continuous (upper n))
    (hM : Continuous (fun g : C(Upper n, ℝ) => upperMean P g)) :
    Continuous (Function.uncurry fun (y : C(Upper n, ℝ) × C(Signed, ℂ)) (R : Arr) =>
      (↑(y.1 (upper n R) - upperMean P y.1) : ℂ) * contrast n y.2 R) := by
  have hev : Continuous (fun q : (C(Upper n, ℝ) × C(Signed, ℂ)) × Arr =>
      q.1.1 (upper n q.2)) :=
    (upper_eval_continuous n hU).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hmean : Continuous (fun q : (C(Upper n, ℝ) × C(Signed, ℂ)) × Arr =>
      upperMean P q.1.1) :=
    hM.comp (continuous_fst.comp continuous_fst)
  have hreal : Continuous (fun q : (C(Upper n, ℝ) × C(Signed, ℂ)) × Arr =>
      q.1.1 (upper n q.2) - upperMean P q.1.1) :=
    hev.sub hmean
  have hcon : Continuous (fun q : (C(Upper n, ℝ) × C(Signed, ℂ)) × Arr =>
      contrast n q.1.2 q.2) :=
    (contrast_joint_continuous n).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact (Complex.continuous_ofReal.comp hreal).mul hcon

public theorem TypicalJointIntegral : Parisi.TypicalJointIntegralStatement := by
  intro hParam hUpper hMean
  have hP : ∀ (Y : Type) [TopologicalSpace Y] (E : Type) [RCLike E] (P : Law Arr)
      (F : Y → Arr → E), Continuous (Function.uncurry F) →
      Continuous (fun y => ∫ R, F y R ∂P.toMeasure) := hParam
  have hU : ∀ m : ℕ, Continuous (upper m) := hUpper
  have hM : ∀ (P : Law Arr) (m : ℕ), Continuous (fun g : C(Upper m, ℝ) => upperMean P g) := hMean
  unfold Parisi.TypicalCenteredContStatement
  intro P n
  have key := hP (C(Upper n, ℝ) × C(Signed, ℂ)) ℂ P
    (fun (y : C(Upper n, ℝ) × C(Signed, ℂ)) (R : Arr) =>
      (↑(y.1 (upper n R) - upperMean P y.1) : ℂ) * contrast n y.2 R)
    (integrand_continuous n P (hU n) (hM P n))
  exact key

end Parisi.Typical.Proofs
