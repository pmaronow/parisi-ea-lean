module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private theorem sens_convex_sq (s x y : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (x + s * (y - x)) ^ 2 ≤ (1 - s) * x ^ 2 + s * y ^ 2 := by
  have h : (1 - s) * x ^ 2 + s * y ^ 2 - (x + s * (y - x)) ^ 2 = s * (1 - s) * (x - y) ^ 2 := by
    ring
  have h' : 0 ≤ s * (1 - s) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
  linarith

private theorem sens_bonds_sq_le {V : Type} [Fintype V] [DecidableEq V]
    (a b : Parisi.Noise V) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (j : Parisi.Features V) :
    (Parisi.sensBonds (Parisi.sensLine a (b - a) s) j) ^ 2 ≤
      (1 - s) * (Parisi.sensBonds a j) ^ 2 + s * (Parisi.sensBonds b j) ^ 2 := by
  cases j with
  | inl i => simp [Parisi.sensBonds]
  | inr e =>
    simp only [Parisi.sensBonds, Parisi.sensLine, Pi.sub_apply, Sum.elim_inr]
    exact sens_convex_sq s _ _ hs0 hs1

public theorem SensNormSegment : Parisi.SensNormSegmentStatement := by
  unfold Parisi.SensNormSegmentStatement
  intro V _ _ a b M ha hb s hs
  obtain ⟨hs0, hs1⟩ := hs
  unfold Parisi.Local.sqNorm at ha hb ⊢
  have hs1' : s ≤ 1 := hs1
  refine le_trans (Finset.sum_le_sum (fun j _ => sens_bonds_sq_le a b s hs0 hs1' j)) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hs1')
  have h2 := mul_le_mul_of_nonneg_left hb hs0
  linarith

end Parisi.Sensitivity.Proofs
