module
public import Parisi.Lower.Statements.Goals
public import Parisi.Lower.Statements.Expansion
public import Parisi.Local.Interface
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

theorem lowerRowLimit_of_defect (rows : LowerRowDefectStatement) : LowerRowLimitStatement := by
  intro C D hD
  have hs := hD.2.2.1.sqrt
  rw [Real.sqrt_zero] at hs
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact rows (D n))

theorem lowerCorrection_of_definitions : LowerCorrectionStatement := by
  intro p S
  unfold increment correction
  rw [← sub_add_eq_sub_sub, ← mul_add, sub_add_sub_cancel]

theorem lowerExpansion_of_limits (field : LowerFieldLimitStatement)
    (square : LowerSecondLimitStatement) (rows : LowerRowLimitStatement)
    (correctionEq : LowerCorrectionStatement) (value : LowerValueStatement) :
    LowerExpansionStatement := by
  intro p C D hD Y hY
  have hf := (field p C D hD Y hY).2.2
  have hm := (square p C D hD Y hY).2
  have he := hf.sub (((rows C D hD).sub hm).const_mul (p.t / 4))
  rw [(value p Y).2]
  exact he.congr' (Eventually.of_forall fun n => (correctionEq p (D n)).symm)

theorem lowerTrialBound_of_minimum (minimum : ParisiMinimumStatement)
    (value : LowerValueStatement) : LowerTrialBoundStatement := by
  intro p Y
  have hb : ∀ ν, optimum p ≤ functional p ν := (minimum.1 p).1
  have hint := integral_mono (integrable_const (optimum p)) (value p Y).1 hb
  simpa only [integral_const, probReal_univ, one_smul] using hint

theorem lowerSignError_of_permutations (permute : PermutationsStatement) :
    LowerSignErrorStatement := by
  intro p C D hD
  constructor
  · have h := (((hD.2.2.1.sqrt.const_mul C.val).add hD.2.2.2).const_mul (p.t / 4))
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using h
  · filter_upwards [hD.2.1.eventually (eventually_ge_atTop 2)] with n hn
    exact (permute p _ (D n).K C hn (D n).valid (hD.1 n)).2.2

theorem lowerAlongMixture_of_expansion (expansion : LowerExpansionStatement)
    (bound : LowerTrialBoundStatement) (signErr : LowerSignErrorStatement)
    (transfer : LowerOneSidedStatement) : LowerAlongMixtureStatement := by
  intro p C D hD Y hY
  obtain ⟨herr, hsign⟩ := signErr p C D hD
  exact transfer (fun n => increment p (D n).K) (fun n => first p (D n).K)
    (fun n => second p (D n).K) (fun n => C.val * Real.sqrt (defect (D n).K))
    (fun n => thin (D n).K) (p.t / 4) _ _ (div_nonneg p.ht.le (by norm_num))
    (bound p Y) (expansion p C D hD Y hY) herr hsign

theorem lowerRegularSubsequence_of_monotone : LowerRegularSubsequenceStatement := by
  intro C D hD k hk
  exact ⟨fun n => hD.1 (k n), hD.2.1.comp hk.tendsto_atTop,
    hD.2.2.1.comp hk.tendsto_atTop, hD.2.2.2.comp hk.tendsto_atTop⟩

theorem lowerEventual_of_typical (typical : TypicalStatement)
    (subseq : LowerRegularSubsequenceStatement) (along : LowerAlongMixtureStatement) :
    LowerEventualStatement := by
  intro p C D hD ε hε
  by_contra hfail
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hfail)
  have hkD := subseq C D hD k hk
  obtain ⟨l, Y, hl, hY⟩ := (typical p C _ hkD).1
  obtain ⟨n, hn⟩ := (along p C _ (subseq C _ hkD l hl) Y hY ε hε).exists
  exact hbad (l n) hn

theorem lower_of_limits (ev : LowerEventualStatement) (field : LowerFieldLimitStatement)
    (square : LowerSecondLimitStatement) (expansion : LowerExpansionStatement) :
    LowerStatement := by
  intro p C D hD
  refine ⟨ev p C D hD, ?_⟩
  intro Y hY
  obtain ⟨hu, hi, ht⟩ := field p C D hD Y hY
  exact ⟨hu, hi, ht, (square p C D hD Y hY).2, expansion p C D hD Y hY⟩

end Parisi
