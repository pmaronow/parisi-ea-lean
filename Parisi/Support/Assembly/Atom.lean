module
public import Parisi.Support.Statements.Atom
public import Parisi.Support.Assembly.Harmonic

public section
open MeasureTheory Filter
namespace Parisi

theorem supportUnitIntegrable : SupportUnitIntegrableStatement := by
  intro Q Y hm hb
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun G => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb G).1]
  exact (hb G).2

theorem supportAtomBounds_of_sandwich (hint : SupportUnitIntegrableStatement)
    (hs : SupportSandwichStatement) : SupportAtomBoundsStatement := by
  intro Q f hm hb n
  have hz : Measurable (fun G => (1 - supportValue f G) ^ n) :=
    (measurable_const.sub hm).pow_const n
  have hunit (G : Law Signed) :
      0 ≤ (1 - supportValue f G) ^ n ∧ (1 - supportValue f G) ^ n ≤ 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr (hb G).2) n,
      pow_le_one₀ (sub_nonneg.mpr (hb G).2) (sub_le_self _ (hb G).1)⟩
  refine hs Q _ (measurableSet_eq_fun hm measurable_const) _ (hint Q _ hz hunit) hunit ?_
  intro G hG
  simp only [show supportValue f G = 0 from hG, sub_zero, one_pow]

theorem supportPositive_of_scalar (hb : SupportAtomBoundsStatement)
    (hs : SupportScalarZeroStatement) : SupportPositiveStatement := by
  intro Q f p hm hu hp hr
  have h := hs (supportPower Q f) p _ hp measureReal_nonneg (hb Q f hm hu) hr
  have hnull := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have hne : ∀ᵐ G ∂Q.toMeasure, supportValue f G ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hnull
  exact hne.mono fun G hG => lt_of_le_of_ne (hu G).1 (Ne.symm hG)

theorem supportSingleTest_of_recurrence (hb : SupportEvalBoundsStatement)
    (hint : SupportUnitIntegrableStatement) (hm : SupportMeanStatement)
    (hr : SupportRecurrenceStatement) (hp : SupportPositiveStatement) :
    SupportSingleTestStatement := by
  intro hB ν Λ Q hc hq f hf
  let : BorelSpace (Law Signed) := hB
  have hmeas : Measurable (supportValue f) :=
    (ProbabilityMeasure.continuous_integral_continuousMap f).measurable
  have hu := fun G => (hb f hf G).2
  rcases (hu (onSigned ν)).1.eq_or_lt with hzero | hpos
  · have hmean := (hm ν Λ Q hc hq f).trans hzero.symm
    have hvan := (integral_eq_zero_iff_of_nonneg (fun G => (hu G).1)
      (hint Q _ hmeas hu)).mp hmean
    exact hvan.mono fun G hG => by rw [show supportValue f G = 0 from hG, ← hzero]
  · have hs := hp Q f _ hmeas hu hpos (hr ν Λ Q hc hq f hf)
    exact hs.mono fun _ hG => ⟨fun _ => hpos, fun _ => hG⟩

end Parisi
