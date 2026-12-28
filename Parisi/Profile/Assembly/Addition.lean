module
public import Parisi.Profile.Statements.Addition

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

theorem profileCoshMeas_of_mean (spin : SpinKernelStatement)
    (cont : profileIncidentContinuousStatement) (param : profileParametricMeanStatement) :
    profileCoshMeasStatement := by
  intro p V _ _ K i
  have hd : Measurable (deleteSite p K i).realized :=
    (spin.2.2.1 _ p (cavityProfile K i)).1
  refine param (ℝ × ProfileEnv i) (Spin (Outside i))
    (fun x => (deleteSite p K i).realized x.2.1)
    (fun x τ => 2 * Real.cosh (x.1 + incident p K i x.2.2 τ))
    (hd.comp (measurable_fst.comp measurable_snd)) ?_
  intro τ
  have hc : Continuous (fun x : ℝ × ProfileEnv i => incident p K i x.2.2 τ) :=
    (cont p V K i).comp (by fun_prop : Continuous (fun x : ℝ × ProfileEnv i => (x.2.2, τ)))
  exact (continuous_const.mul (Real.continuous_cosh.comp (continuous_fst.add hc))).measurable

theorem profileLogChange_of_spinSum (spin : SpinKernelStatement)
    (extSpin : profileExtendBijectiveStatement) (energy : profileEnergySplitStatement)
    (splitSum : profileSpinSumStatement) (ratio : profileLogRatioStatement) :
    profileLogChangeStatement := by
  intro p V _ _ K i hK z
  let D := profileEnergy p (cavityProfile K i) (profileRead p i z).2.1
  let Y := fun τ => (profileRead p i z).1 + incident p K i (profileRead p i z).2.2 τ
  have hs := splitSum V i (extSpin V i) (profileEnergy p K z) D Y (energy p V K i hK z)
  have hd := spin.1 _ D
  exact ratio _ D Y _ hd.1 (spin.1 V (profileEnergy p K z)).1 hd.2.2.1 hs

theorem profilePressureMass_of_empty (spin : SpinKernelStatement)
    (empty : profileEmptyEnergyStatement) : profilePressureMassStatement := by
  intro p V _ _ K
  cases isEmpty_or_nonempty V with
  | inl h =>
    have hz : ∀ z, profileLogZ p K z = 0 := by
      intro z
      unfold profileLogZ
      rw [(spin.1 V (profileEnergy p K z)).2.2.2.1 h (empty p V K h z), Real.log_one]
    simp [hz]
  | inr h =>
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold pressure profileLogZ
    rw [mul_div_cancel₀ _ hn]

theorem profileDeletedRead_of_read (read : profileReadLawStatement) :
    profileDeletedReadStatement := by
  intro p V _ _ i
  have h := read p V i
  exact measurePreserving_fst.comp (measurePreserving_snd.comp h)

theorem profileIntegratedGap_of_change (spin : SpinKernelStatement)
    (read : profileReadLawStatement) (del : profileDeletedReadStatement)
    (meas : profileCoshMeasStatement) (changeLog : profileLogChangeStatement)
    (mass : profilePressureMassStatement) (pull : profilePullbackGapStatement) :
    profileIntegratedGapStatement := by
  intro p V _ _ K i hK
  have h := pull _ _ _ _ _ _ _ _ (profileLogZ p K) (profileLogZ p (cavityProfile K i))
    (fun x : ℝ × ProfileEnv i => Real.log (profileCosh p K i x.1 x.2))
    (del p V i) (read p V i) (spin.2.2.1 V p K).2.1
    (spin.2.2.1 _ p (cavityProfile K i)).2.1 (meas p V K i).log (changeLog p V K i hK)
  rw [mass p V K, mass p _ (cavityProfile K i)] at h
  exact h

theorem profileAddition_of_gap (gap : profileIntegratedGapStatement)
    (nested : profileNestedIntegralStatement) : profileAdditionStatement := by
  intro p V _ _ K i hK
  have h := gap p V K i hK
  have hn := nested ℝ (Noise (Outside i)) (Outside i → ℝ)
    (gaussianReal 0 p.γ.toNNReal) (iid (Features (Outside i))).toMeasure
    (iid (Outside i)).toMeasure (fun x => Real.log (profileCosh p K i x.1 x.2)) h.1
  exact ⟨hn.1, h.2.trans hn.2⟩

end Parisi
