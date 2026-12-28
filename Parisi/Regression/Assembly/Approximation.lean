module
public import Parisi.Regression.Statements.Approximation
import Mathlib.Tactic.NormNum

public section
open MeasureTheory
namespace Parisi

theorem RegZeroFrequency_of_definition : RegZeroFrequencyStatement := by
  intro p C s
  have hh : regH 0 = 2 := by norm_num [regH]
  have eq : regFactor p s 0 = ↑(Real.exp (2 * (p.t * regRow s) - 2 * regCenter p s)) := by
    simp [regFactor, regConstExp, hh, Complex.ofReal_exp, sub_eq_add_neg, add_comm]
  exact ⟨eq, by rw [eq, Complex.ofReal_re]; exact Real.exp_pos _⟩

theorem RegPrefactor_of_moments (rows : RegRowsStatement) (factor : RegFactorBoundsStatement) :
    RegPrefactorStatement := by
  intro p C s hm ω
  exact factor p C s ω (rows p C s) hm.1

theorem RegDiffL2_of_square (second : RegSecondMomentsStatement)
    (maps : RegExponentMapsStatement) (diff : RegDifferenceStatement)
    (sq : RegSquareArithmeticStatement) (avg : RegSquareIntegralStatement) :
    RegDiffL2Statement := by
  intro p C s hp hv ω a
  have r := second p C s
  have b := r.1.2.2.2
  apply avg p C s ω a hp hv (maps p C s ω a).1
  intro x
  exact sq p C ω _ b.1 b.2.1 _ _ _ (norm_nonneg _) (diff p C s ω a r.2.2 x)

theorem RegSizeL2_of_moments (second : RegSecondMomentsStatement)
    (maps : RegExponentMapsStatement) (pref : RegPrefactorStatement)
    (bound : RegSizeArithmeticStatement) (avg : RegSizeIntegralStatement) :
    RegSizeL2Statement := by
  intro p C s hp hm ω a
  have r := second p C s
  exact avg p C s ω a hp hm (maps p C s ω a).2.1
    (bound p C s ω a r.1 r.2.2 (pref p C s hm ω))

theorem RegApproximation_of_squares (sample : RegSampleSiteStatement) (rows : RegRowsStatement)
    (fluc : RegFluctuationStatement) (mom : RegMomentsStatement) (pref : RegPrefactorStatement)
    (diff : RegDiffL2Statement) (size : RegSizeL2Statement) (maps : RegExponentMapsStatement)
    (seg : RegExpSegmentStatement) (cs : RegCauchyStatement) : RegApproximationStatement := by
  intro gauss rep shift gauge bl p C s ω
  have hp : IsProbabilityMeasure (regLaw p s) := ((sample rep p C s).2 (regShift p s)).2.2.2.1
  have hm := mom gauss rep shift gauge bl p C s
  have hc := pref p C s hm ω
  refine ⟨hc.1, fun a => ?_⟩
  have ht : ∀ x, ‖regPoint p s ω a x‖ ≤ regDiff p s ω a x * regSize p s ω a x := by
    intro x
    unfold regPoint
    rw [← (hc.2 a x).2]
    exact seg _ _
  have h := cs _ _ _ _ _ _ _ (diff p C s hp (fluc rep gauge bl p C s) ω a)
    (size p C s hp hm ω a) (maps p C s ω a).2.2 ht
  refine ⟨h.1, h.2.trans_eq ?_⟩
  unfold regRate
  rw [Real.sqrt_mul' (regP p C ω) (rows p C s).2.2.2.1, mul_right_comm]

end Parisi
