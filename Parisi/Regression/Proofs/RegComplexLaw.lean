module
public import Parisi.Regression.Statements.Tests

namespace Parisi.Regression.Proofs

open MeasureTheory

private def boxSet (C : ℝ) : Set (ℕ → ℕ → ℝ) :=
  Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-C) C

private lemma isCompact_boxSet (C : ℝ) : IsCompact (boxSet C) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

private lemma regBoxRead_mem_boxSet {C : Parisi.Local.Radius} (R : Parisi.Overlaps C.val) :
    Parisi.regBoxRead (C := C) R ∈ boxSet C.val :=
  Set.mem_univ_pi.mpr fun a => Set.mem_univ_pi.mpr fun b => (R a b).property

private lemma measurable_regBoxRead {C : Parisi.Local.Radius} :
    Measurable (fun R : Parisi.Overlaps C.val => Parisi.regBoxRead (C := C) R) := by
  refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
  exact measurable_subtype_coe.comp ((measurable_pi_apply b).comp (measurable_pi_apply a))

private lemma measurable_sign_bool : Measurable Parisi.sign :=
  measurable_from_top

private lemma measurable_spin_entry {V : Type} (c : ℕ) (x : V) :
    Measurable (fun τ : ℕ → Parisi.Spin V => Parisi.sign (τ c x)) :=
  measurable_sign_bool.comp ((measurable_pi_apply x).comp (measurable_pi_apply c))

private lemma measurable_weighted_entry {V : Type} [Fintype V] (w : V → ℝ) (a b : ℕ) :
    Measurable (fun τ : ℕ → Parisi.Spin V => Parisi.weighted w τ a b) := by
  unfold Parisi.weighted Parisi.u
  exact Finset.measurable_sum _ fun x _ =>
    measurable_const.mul ((measurable_spin_entry a x).mul (measurable_spin_entry b x))

private lemma measurable_regR_sample {C : Parisi.Local.Radius} (s : Parisi.RegSite C) :
    Measurable (fun τ : Parisi.RegSample s.U => Parisi.regR s τ) := by
  refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
  exact measurable_weighted_entry (Parisi.regK s) a b

private lemma regR_mem_boxSet {C : Parisi.Local.Radius} (s : Parisi.RegSite C)
    (hrange : Parisi.regRange s) (τ : Parisi.RegSample s.U) :
    Parisi.regR s τ ∈ boxSet C.val :=
  Set.mem_univ_pi.mpr fun a => Set.mem_univ_pi.mpr fun b => abs_le.mp (hrange.2 τ a b)

public theorem RegComplexLaw : Parisi.RegComplexLawStatement := by
  intro p C s hrange hprob hreal
  unfold Parisi.regLawRead Parisi.regSpinMean
  intro f hf
  obtain ⟨M, hM⟩ := (isCompact_boxSet C.val).exists_bound_of_continuousOn hf.continuousOn
  have hbdd1 : ∀ R : Parisi.Overlaps C.val, ‖f (Parisi.regBoxRead (C := C) R)‖ ≤ M :=
    fun R => hM _ (regBoxRead_mem_boxSet R)
  have hbdd2 : ∀ x : Parisi.RegObs s.U, ‖f (Parisi.regR s x.2)‖ ≤ M :=
    fun x => hM _ (regR_mem_boxSet s hrange x.2)
  have hI1 : Integrable (fun R : Parisi.Overlaps C.val => f (Parisi.regBoxRead (C := C) R))
      (Parisi.regMinus p s).toMeasure :=
    Integrable.of_bound (hf.measurable.comp measurable_regBoxRead).aestronglyMeasurable M
      (ae_of_all _ hbdd1)
  have hI2 : Integrable (fun x : Parisi.RegObs s.U => f (Parisi.regR s x.2))
      (Parisi.regQ (Parisi.regPlain p s)) :=
    Integrable.of_bound
      (hf.measurable.comp ((measurable_regR_sample s).comp measurable_snd)).aestronglyMeasurable M
      (ae_of_all _ hbdd2)
  refine ⟨hI1, hI2, Complex.ext ?_ ?_⟩
  · have e1 : (∫ R, f (Parisi.regBoxRead (C := C) R) ∂(Parisi.regMinus p s).toMeasure).re =
        ∫ R, (f (Parisi.regBoxRead (C := C) R)).re ∂(Parisi.regMinus p s).toMeasure :=
      (integral_re hI1).symm
    have e2 : (∫ x, f (Parisi.regR s x.2) ∂Parisi.regQ (Parisi.regPlain p s)).re =
        ∫ x, (f (Parisi.regR s x.2)).re ∂Parisi.regQ (Parisi.regPlain p s) :=
      (integral_re hI2).symm
    rw [e1, e2]
    exact hreal (fun z => (f z).re) (Complex.continuous_re.comp hf)
  · have e1 : (∫ R, f (Parisi.regBoxRead (C := C) R) ∂(Parisi.regMinus p s).toMeasure).im =
        ∫ R, (f (Parisi.regBoxRead (C := C) R)).im ∂(Parisi.regMinus p s).toMeasure :=
      (integral_im hI1).symm
    have e2 : (∫ x, f (Parisi.regR s x.2) ∂Parisi.regQ (Parisi.regPlain p s)).im =
        ∫ x, (f (Parisi.regR s x.2)).im ∂Parisi.regQ (Parisi.regPlain p s) :=
      (integral_im hI2).symm
    rw [e1, e2]
    exact hreal (fun z => (f z).im) (Complex.continuous_im.comp hf)

end Parisi.Regression.Proofs
