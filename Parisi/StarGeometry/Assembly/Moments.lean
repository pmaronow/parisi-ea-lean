module
public import Parisi.StarGeometry.Statements.Moments
public import Parisi.StarGeometry.Statements.Design
import Mathlib.Algebra.BigOperators.Fin

public section
namespace Parisi
open Spatial

theorem sgParity_of_parts (size : sgToggleSizeStatement)
    (value : sgToggleValueStatement) : sgParityStatement := by
  intro d L B k
  induction k with
  | zero =>
    intro f _
    constructor
    · simp [sgTarget, sgParity]
    · intro σ _
      simp [sgParity, sgPair, character]
  | succ k ih =>
    intro f hf
    obtain ⟨hT, hv⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    refine ⟨size d L B _ k (f 0) hT (hf 0), ?_⟩
    intro σ hp
    rw [Fin.prod_univ_succ, hv σ hp]
    exact value d L B _ (f 0) σ hp

theorem sgPower_of_parts (ks : sgKSumStatement) (mass : sgWeightMassStatement)
    (row : sgGradRowStatement) (words : sgWordMassStatement)
    (distribute : sgDistributeStatement) (parity : sgParityStatement) : sgPowerStatement := by
  intro g d L B k
  have reduced := fun f (hf : f ∈ sgWords d L k) =>
    parity d L B k f (Fintype.mem_piFinset.mp hf)
  refine ⟨words d L k (mass d L (ks g d L)), fun f hf => (reduced f hf).1, ?_⟩
  intro σ hp
  rw [row g d L σ, distribute d L k σ]
  exact Finset.sum_congr rfl fun f hf =>
    congrArg (sgCoeff f * ·) ((reduced f hf).2 σ hp)

theorem sgPairBlock_of_parts (cut : sgCutStatement)
    (anchors : sgAnchorsStatement) : sgPairBlockStatement := by
  intro g d L B T h0 he sub dis
  obtain ⟨edge, touch⟩ := anchors g d L
  constructor
  · intro _
    exact ⟨Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr he),
      cut g d L {0, unit d L} 0 (by simp) edge, dis, fun z hz => touch z (sub hz)⟩
  · intro j l ne
    exact (ne (Subsingleton.elim j l)).elim

theorem sgPairRate_of_parts (blocks : sgPairBlockStatement)
    (mono : sgRateMonoStatement) : sgPairRateStatement := by
  intro g p C d L B T k hC h0 he transfer target
  obtain ⟨sub, dis, card⟩ := target
  have h := transfer 1 (fun _ => {0, unit d L}) (fun _ => T) T
    (blocks g d L B T h0 he sub dis) dis
  have hD : 0 ≤ Real.log d.val := Real.log_nonneg (Nat.one_le_cast.mpr d.property)
  refine le_trans ?_ (mono C (Real.log d.val) B.card T.card B.card k hC hD
    (Nat.cast_nonneg _) le_rfl (Nat.cast_le.mpr card))
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, Fin.val_zero] at h
  exact h

theorem sgMomentRaw_of_parts (power : sgPowerStatement) (slots : sgSlotsStatement)
    (pair : sgPairRateStatement) (sum : sgSumStatement) : sgMomentRawStatement := by
  intro g rep p C d L B j hC h0 he transfer
  let k := 2*j
  obtain ⟨mass, targets, expansion⟩ := power g d L B k
  exact sum rep p d L B 2 2 (fun σ => (grad d L σ 0)^k) _ (sgWords d L k)
    sgCoeff (fun f => sgPair (sgParity B k f)) ((2:ℝ)^k) (sgRate C (Real.log d.val) B.card k)
    (slots d L k ∅).1 (fun f _ => (slots d L k (sgParity B k f)).2)
    expansion mass (Real.exp_pos _).le (fun f hf =>
      pair g p C d L B _ k hC h0 he transfer (targets f hf))

end Parisi
