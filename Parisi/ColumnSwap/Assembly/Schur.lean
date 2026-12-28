module
public import Parisi.ColumnSwap.Statements.Schur

public section
namespace Parisi
open Spatial ColumnSwap

theorem csEnvelope_of_atoms (off : csOffsetsStatement) (atom : csAtomChangeStatement)
    (total : csEnvelopeSumStatement) (point : csEnvelopePointStatement) : csEnvelopeStatement := by
  intro d L n R C b s hC
  constructor
  · refine total C b s hC.2 ?_
    intro a ha
    exact (off b s a.offsets).1.trans (Nat.mul_le_mul_left 2 (hC.1 a ha).2.2.1)
  intro σ z y
  apply point
  intro a ha
  refine ⟨(hC.1 a ha).1, fun hn => atom n a b s z y σ (hC.1 a ha).2.1 ?_ ?_⟩
  · exact fun h => hn ((off b s a.offsets).2 _ |>.mpr (.inl h))
  · exact fun h => hn ((off b s a.offsets).2 _ |>.mpr (.inr h))

theorem csDelta_of_envelope (env : csEnvelopeStatement) (reindex : csReindexStatement) :
    csDeltaStatement := by
  intro d L n R C b s σ H t hC ht hH
  obtain ⟨hSum, hPoint⟩ := env n R C b s hC
  refine reindex _ _ _ _ ht hSum ?_
  intro z y
  rw [deltaMat, abs_mul]
  exact mul_le_mul (hPoint σ z y) (hH z y) (abs_nonneg _) ((abs_nonneg _).trans (hPoint σ z y))

theorem csCutNorm_of_schur (delta : csDeltaStatement) (schur : csSchurStatement)
    (compose : csActMulStatement) (bilin : csBilinearStatement) : csCutNormStatement := by
  intro d L n R C b s σ P H t hC hP ht hH
  have h := schur _ _ (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ht)
    (delta n R C b s σ H t hC ht hH)
  suffices hop : OpBound (mul P (deltaMat C.value b s σ H)) (4 * C.width * t) from
    ⟨hop, bilin _ _ hop⟩
  refine ⟨h.1, fun v => ?_⟩
  rw [compose]
  exact (hP.2 _).trans (by simpa only [one_pow, one_mul] using h.2 v)

end Parisi
