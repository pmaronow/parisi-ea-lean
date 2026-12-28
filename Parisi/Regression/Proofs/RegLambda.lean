module
public import Parisi.Regression.Statements.Tests

namespace Parisi.Regression.Proofs

private theorem regReadOff_continuous {n : ℕ} (F : Parisi.Local.Test n) (hF : Continuous F) :
    Continuous (fun R : ℕ → ℕ → ℝ => ((Parisi.Local.readOff F R : ℝ) : ℂ)) := by
  refine Complex.continuous_ofReal.comp ?_
  refine hF.comp ?_
  refine continuous_pi fun i => ?_
  exact (continuous_apply _).comp (continuous_apply _)

private theorem regSpinMean_eq_lawMean {C : Parisi.Local.Radius} (p : Parisi.Parameters)
    (s : Parisi.RegSite C)
    {n : ℕ} (F : Parisi.Local.Test n) (hF : Continuous F) (hLaw : Parisi.regLawRead p s) :
    Parisi.regSpinMean (Parisi.regPlain p s) (Parisi.regSpinF s F) =
      ↑(Parisi.regLambda p s F) := by
  have hc := regReadOff_continuous F hF
  obtain ⟨_, _, hmean⟩ := hLaw (fun R => ((Parisi.Local.readOff F R : ℝ) : ℂ)) hc
  have hsp : Parisi.regSpinMean (Parisi.regPlain p s) (Parisi.regSpinF s F) =
      ∫ R, ((Parisi.Local.readOff F (Parisi.regBoxRead R) : ℝ) : ℂ)
        ∂(Parisi.regMinus p s).toMeasure :=
    hmean.symm
  rw [hsp, integral_complex_ofReal]
  rfl

public theorem RegLambda : Parisi.RegLambdaStatement := by
  unfold Parisi.RegLambdaStatement
  intro p C s n F hF hLaw
  exact regSpinMean_eq_lawMean p s F hF hLaw

end Parisi.Regression.Proofs
