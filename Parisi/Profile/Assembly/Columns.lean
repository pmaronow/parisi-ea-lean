module
public import Parisi.Profile.Statements.Columns

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

theorem profileColumnBijective_of_parts (inj : profileColumnInjectiveStatement)
    (surj : profileColumnSurjectiveStatement) : profileColumnBijectiveStatement :=
  fun V i => ⟨inj V i, surj V i⟩

theorem profileReadLaw_of_groups (bij : profileColumnBijectiveStatement)
    (changeIndex : profileReindexStatement) (group : profileGroupLawStatement)
    (scale : profileScaleFieldStatement) : profileReadLawStatement := by
  intro p V _ _ i
  have a := changeIndex _ _ (profileColumn i) (bij V i)
  have b := group (Features (Outside i)) (Outside i)
  exact ((scale p).prod (MeasurePreserving.id (profileEnvMeasure i))).comp (b.comp a)

theorem profileEnergySplit_of_columns (bij : profileColumnBijectiveStatement)
    (splitSum : profileColumnSumStatement) (keep : profileKeepTermsStatement)
    (bond : profileBondTermsStatement) : profileEnergySplitStatement := by
  intro p V _ _ K i hK z τ b
  have hk := keep p V K i τ b
  have hj := bond p V K i hK τ b
  unfold profileEnergy amplitudeEnergy
  rw [splitSum V i (bij V i)]
  simp_rw [fun e => (hk e).1, fun e => (hk e).2, fun j => (hj j).1, fun j => (hj j).2]
  have hi : feature (profileExtend i (τ,b)) (Sum.inl i) = sign b := by
    simp [feature, profileExtend]
  have hstar : (∑ j : Outside i, Real.sqrt (p.t * K i j.val) * z (profileBond i j) *
      (sign b * sign (τ j))) = sign b * incident p K i (profileRead p i z).2.2 τ := by
    unfold incident
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [profileRead, Function.comp_apply]
    ac_rfl
  rw [hi, hstar, mul_add, add_left_comm, mul_comm _ (sign b)]
  rfl

end Parisi
