module
public import Parisi.Retention.Statements.Integration
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi
open Local Contracts

theorem retentionIntegrable_of_envelope (hm : retentionMeansMeasurableStatement)
    (hb : retentionMeanEnvelopeStatement) (hi : retentionBoundedIntegralStatement) :
    retentionIntegrableStatement := by
  intro rid p C X hr
  obtain ⟨B, b⟩ := hb rid p C
  have h := b X hr
  refine ⟨(hi _ B (hm p X).1 ?_).1, hi _ B (hm p X).2.2 ?_⟩
  · intro α hα
    obtain ⟨hd, hl, hu⟩ := h α hα
    exact ⟨hd, hl.trans hu⟩
  · intro α hα
    obtain ⟨hd, hl, hu⟩ := h α hα
    exact ⟨hd.trans hl, hu⟩

theorem retentionIntegrated_of_pointwise (hp : retentionPointwiseStatement)
    (hi : retentionIntegrableStatement) (hb : retentionMeanEnvelopeStatement)
    (hd : retentionDominatedStatement) : retentionIntegratedStatement := by
  intro rid lower p C D reg
  obtain ⟨B, b⟩ := hb rid p C
  refine hd (fun n => retentionMeanDeficit p (D n).K) B
    (fun n => (hi rid p C (D n) (reg.1 n)).1) ?_ (hp rid lower p C D reg)
  intro n α hα
  obtain ⟨hl, hm, hu⟩ := b (D n) (reg.1 n) α hα
  exact ⟨hl, hm.trans hu⟩

theorem retentionPressureBalance_of_gap (hi : retentionIntegrableStatement)
    (hg : retentionGapBalanceStatement) (hb : retentionIntegrateBalanceStatement) :
    retentionPressureBalanceStatement := by
  intro rid p C X hr
  obtain ⟨_, _, h⟩ := rid p
  obtain ⟨_, stats, hinc, heq⟩ := h _ X.K X.valid
  obtain ⟨hd, ha, _⟩ := hi rid p C X hr
  rw [heq]
  exact hb _ _ _ _ ha hd hinc (fun α hα => hg p X α (stats α hα).1)

theorem retentionSqueeze_of_pressure (hi : retentionIntegrableStatement)
    (hd : retentionIntegratedStatement) (hb : retentionPressureBalanceStatement)
    (hr : retentionRowLimitStatement) (he : retentionRemainderStatement) :
    retentionSqueezeStatement := by
  intro rid lower perm p C D reg
  have hlim := ((hd rid lower p C D reg).const_mul 2).add
    (he _ _ p.t reg.2.1 (hr D reg.2.2.1))
  rw [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => (hi rid p C (D n) (reg.1 n)).2.2) ?_
  exact (reg.2.1.eventually (eventually_ge_atTop 2)).mono fun n hn => by
    have h := (perm p _ (D n).K C hn (D n).valid (reg.1 n)).1
    rw [hb rid p C (D n) (reg.1 n)]
    linarith only [h]

theorem retention_of_squeeze (hi : retentionIntegrableStatement)
    (hs : retentionSqueezeStatement) :
    RetentionIdentityStatement → LowerStatement → PermutationsStatement → RetentionStatement := by
  intro rid lower perm p C D reg
  exact ⟨fun n => (hi rid p C (D n) (reg.1 n)).2.1, hs rid lower perm p C D reg⟩

end Parisi
