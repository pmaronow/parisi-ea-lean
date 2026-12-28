module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open MeasureTheory

private lemma two_m_one_le (m : ℕ) (hm : 4 ≤ m) : (1 : ENNReal) ≤ ((2 * m : ℕ) : ENNReal) := by
  exact_mod_cast (show 1 ≤ 2 * m by omega)

private lemma two_m_ne_zero (m : ℕ) (hm : 4 ≤ m) : ((2 * m : ℕ) : ENNReal) ≠ 0 := by
  exact_mod_cast (show 2 * m ≠ 0 by omega)

private lemma lp_const_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : ENNReal) (hp0 : p ≠ 0) (hp : p ≠ ⊤) (b : ℝ) (hb : 0 ≤ b) :
    lpNorm (fun _ : X => b) p μ = b := by
  rw [lpNorm_const' hp0 hp b, probReal_univ, Real.one_rpow, mul_one, Real.norm_of_nonneg hb]

private lemma lp_pair_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (p : ENNReal) (hp1 : 1 ≤ p) (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (F G : X → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hF : MemLp F p μ) (hG : MemLp G p μ) (hbound : ∀ x, |F x - G x| ≤ b) :
    lpNorm F p μ ≤ lpNorm G p μ + b ∧ lpNorm G p μ ≤ lpNorm F p μ + b := by
  have hc : MemLp (fun _ : X => b) p μ := memLp_const b
  have hpt : ∀ x, ‖(F - G) x‖ ≤ (fun _ : X => b) x := fun x => by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hbound x
  have hdiff : lpNorm (F - G) p μ ≤ b :=
    le_of_le_of_eq (lpNorm_mono_real hc hpt) (lp_const_eq μ p hp0 hp b hb)
  have h1 : lpNorm F p μ ≤ lpNorm G p μ + lpNorm (F - G) p μ :=
    lpNorm_le_lpNorm_add_lpNorm_sub' hG hp1
  have h2 : lpNorm G p μ ≤ lpNorm F p μ + lpNorm (F - G) p μ :=
    lpNorm_le_lpNorm_add_lpNorm_sub hF hp1
  constructor
  · linarith
  · linarith

public theorem LCHighNear : Parisi.LCHighNearStatement := by
  intro d L μ hμ m F G b hm hb hF hG hbound
  unfold Parisi.lcHighLp
  exact lp_pair_bound μ (((2 * m : ℕ)) : ENNReal) (two_m_one_le m hm) (two_m_ne_zero m hm)
    (ENNReal.natCast_ne_top _) F G b hb hF hG hbound

public theorem _root_.Parisi.LCHighNear : Parisi.LCHighNearStatement :=
  Parisi.LocalChain.Proofs.LCHighNear

end Parisi.LocalChain.Proofs
