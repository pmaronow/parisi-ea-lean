module
public import Parisi.Regression.Statements.Branch

namespace Parisi.Regression.Proofs

open MeasureTheory

private theorem regWord_sub_smul (n : ℕ) (c : ℂ) (A B : ℕ → ℂ) :
    Parisi.regWord n (fun a => A a - c * B a) = Parisi.regWord n A - c * Parisi.regWord n B := by
  unfold Parisi.regWord
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem regPoint_word {C : Parisi.Local.Radius} (p : Parisi.Parameters) (s : Parisi.RegSite C)
    (n : ℕ) (ω : ℝ) (x : Parisi.RegObs s.U) :
    Parisi.regWord n (fun a => Parisi.regPoint p s ω a x) =
      Parisi.regWord n (fun a => Complex.exp (Parisi.regZ p s ω a x)) -
        Parisi.regFactor p s ω * Parisi.regSpinWord p s n ω x.2 := by
  unfold Parisi.regPoint
  rw [regWord_sub_smul]
  rfl

private theorem regLinearRewrite_core : Parisi.RegLinearRewriteStatement := by
  unfold Parisi.RegLinearRewriteStatement
  intro p C s n F ω M hP hEval hB
  have : IsProbabilityMeasure (Parisi.regLaw p s) := hP
  obtain ⟨hInt, hVal⟩ := hEval true

  have hG : Integrable (fun x : Parisi.RegObs s.U =>
      Parisi.regSpinGG p s F ω (Parisi.regMu p s F) x.2) (Parisi.regLaw p s) :=
    Integrable.of_bound ((hB.1.comp measurable_snd).aestronglyMeasurable) (4 * n * M)
      (Filter.Eventually.of_forall fun x => hB.2.2 x.2)
  have hGc : Integrable (fun x : Parisi.RegObs s.U =>
      Parisi.regFactor p s ω * Parisi.regSpinGG p s F ω (Parisi.regMu p s F) x.2)
      (Parisi.regLaw p s) := hG.const_mul _
  have hShift : Parisi.regShiftGG p s F ω =
      ∫ x, Parisi.regSpinGG p s F ω (Parisi.regMu p s F) x.2 ∂Parisi.regLaw p s := rfl
  have hsub : ∫ x, (Parisi.regIntegrated p s F ω true x -
      Parisi.regFactor p s ω * Parisi.regSpinGG p s F ω (Parisi.regMu p s F) x.2)
        ∂Parisi.regLaw p s =
      (∫ x, Parisi.regIntegrated p s F ω true x ∂Parisi.regLaw p s) -
        Parisi.regFactor p s ω *
          ∫ x, Parisi.regSpinGG p s F ω (Parisi.regMu p s F) x.2 ∂Parisi.regLaw p s := by
    rw [integral_sub hInt hGc, integral_const_mul]

  have hSpin : ∀ x : Parisi.RegObs s.U, Parisi.regSpinGG p s F ω (Parisi.regMu p s F) x.2 =
      Parisi.regCenterTest p s F x.2 * Parisi.regSpinWord p s n ω x.2 := fun x => rfl
  have hIntE : ∀ x : Parisi.RegObs s.U, Parisi.regIntegrated p s F ω true x =
      Parisi.regCenterTest p s F x.2 *
        Parisi.regWord n (fun a => Complex.exp (Parisi.regZ p s ω a x)) := fun x => rfl
  have hPt : ∀ x : Parisi.RegObs s.U,
      Parisi.regIntegrated p s F ω true x -
        Parisi.regFactor p s ω * Parisi.regSpinGG p s F ω (Parisi.regMu p s F) x.2 =
      Parisi.regCenterTest p s F x.2 * Parisi.regWord n (fun a => Parisi.regPoint p s ω a x) := by
    intro x
    rw [hIntE x, hSpin x, regPoint_word]
    ring
  rw [hVal, hShift, ← hsub]
  exact integral_congr_ae (Filter.Eventually.of_forall hPt)

public theorem RegLinearRewrite : Parisi.RegLinearRewriteStatement := by
  exact regLinearRewrite_core

end Parisi.Regression.Proofs
