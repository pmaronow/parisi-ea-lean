module
public import Parisi.Regression.Statements.Branch

namespace Parisi.Regression.Proofs

open MeasureTheory
open Parisi Local Contracts

variable {C : Radius} {n : ℕ}

private lemma regIntegrated_false_eq (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ)
    (x : RegObs s.U) :
    regIntegrated p s F ω false x = regCenterTest p s F x.2 := by
  simp [regIntegrated]

private lemma regSpinF_integrable (p : Parameters) (s : RegSite C) (F : Test n) (M : ℝ)
    [IsProbabilityMeasure (regLaw p s)] (hbd : regBounded (regSpinF s F) M) :
    Integrable (fun x : RegObs s.U => regSpinF s F x.2) (regLaw p s) := by
  have hmeas : Measurable (fun x : RegObs s.U => regSpinF s F x.2) :=
    hbd.1.comp measurable_snd
  exact Integrable.of_bound hmeas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => hbd.2.2 x.2)

private lemma regBranch_false_eq_integral (p : Parameters) (s : RegSite C) (F : Test n) (ω : ℝ)
    (hev : regEvaluated p s F ω) :
    regBranch p s F ω false = ∫ x, regCenterTest p s F x.2 ∂(regLaw p s) := by
  rw [(hev false).2]
  congr 1
  funext x
  exact regIntegrated_false_eq p s F ω x

private lemma regConstant_core (p : Parameters) (C : Radius) (s : RegSite C) (n : ℕ)
    (F : Test n) (ω M : ℝ)
    (hprob : IsProbabilityMeasure (regLaw p s)) (hev : regEvaluated p s F ω)
    (hbd : regBounded (regSpinF s F) M) :
    regBranch p s F ω false = regSpinMean (regShift p s) (regSpinF s F) - ↑(regMu p s F) := by
  have hint := regSpinF_integrable p s F M hbd
  have hconst : Integrable (fun _ : RegObs s.U => (↑(regMu p s F) : ℂ)) (regLaw p s) :=
    integrable_const _
  have hsub : ∫ x, (regSpinF s F x.2 - ↑(regMu p s F)) ∂(regLaw p s) =
      (∫ x, regSpinF s F x.2 ∂(regLaw p s)) - ∫ _x, (↑(regMu p s F) : ℂ) ∂(regLaw p s) :=
    integral_sub hint hconst
  rw [regBranch_false_eq_integral p s F ω hev]
  change ∫ x, (regSpinF s F x.2 - ↑(regMu p s F)) ∂(regLaw p s) =
    regSpinMean (regShift p s) (regSpinF s F) - ↑(regMu p s F)
  rw [hsub, integral_const, probReal_univ, one_smul]
  rfl

public theorem RegConstant : Parisi.RegConstantStatement := by
  intro p C s n F ω M hprob hev hbd
  exact regConstant_core p C s n F ω M hprob hev hbd

end Parisi.Regression.Proofs
