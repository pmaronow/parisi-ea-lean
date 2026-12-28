module
public import Parisi.Support.Statements.Recurrence

public section
open MeasureTheory
namespace Parisi

theorem supportMean_of_marginal (hm : SupportMarginalStatement) : SupportMeanStatement := by
  intro ν Λ Q hc hq f
  refine Eq.trans ?_ (hm.2.2 ν Λ hc f)
  simpa only [Fin.prod_univ_one, Fin.val_zero, mul_zero, zero_add, supportValue] using
    hq 1 (fun _ => f)

theorem supportPairStep_of_regular (hr : SupportPairsRegularStatement) :
    SupportPairStepStatement := by
  intro Λ f n
  rw [← integral_sub ((hr f n).2 Λ) ((hr f (n + 1)).2 Λ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun R => ?_)
  have h : supportPairs f (n + 1) R =
      supportPairs f n R * (1 - f (R (2 * n) (2 * n + 1))) := by
    exact Fin.prod_univ_castSucc
      (fun j : Fin (n + 1) => 1 - f (R (2 * j.val) (2 * j.val + 1)))
  dsimp only
  rw [h, mul_one_sub, sub_sub_cancel]

theorem supportPivotIdentity_of_change (hcng : SupportBlockChangeStatement)
    (hblock : SupportPivotProductStatement) (hm : SupportMarginalStatement) :
    SupportPivotIdentityStatement := by
  intro ν Λ hc f n hn
  obtain ⟨F, hF⟩ := hblock f n
  obtain ⟨_, hbase, hentry⟩ :=
    hcng Λ hc.1 (2 * n + 1) (supportSwap n) F (supportPairs f n) hF
  have hpivot : supportSwap n 0 = 2 * n := Equiv.swap_apply_left _ _
  have hfresh : supportSwap n (2 * n + 1) = 2 * n + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hgg := hc.2.2.1 (2 * n + 1) (by omega) F f
  simp only [hbase, hentry f, hpivot, hfresh, hm.2.2 ν Λ hc f] at hgg
  rw [mul_comm (supportValue f (onSigned ν))]
  exact hgg

theorem supportOldSum : SupportOldSumStatement := by
  intro Λ f hf n
  refine Finset.sum_nonneg fun i _ => integral_nonneg fun R => mul_nonneg ?_ (hf _).1
  exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hf _).2

theorem supportRecurrence_of_pivot (hp : SupportPivotIdentityStatement)
    (hs : SupportPairStepStatement) (hpow : SupportPairPowerStatement)
    (ho : SupportOldSumStatement) : SupportRecurrenceStatement := by
  intro ν Λ Q hc hq f hf n hn
  rw [hpow Λ Q hq f n, hpow Λ Q hq f (n + 1), ← hs Λ f n, hp ν Λ hc f n hn]
  exact le_add_of_nonneg_right (ho Λ f hf n)

end Parisi
