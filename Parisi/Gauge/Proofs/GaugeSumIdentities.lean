module
public import Parisi.Gauge.Statements.Sampling

namespace Parisi.Gauge.Proofs

private lemma spinProduct_involutive {V : Type} (σ : Parisi.Spin V) :
    Function.Involutive (Parisi.Local.spinProduct σ) := by
  intro τ
  funext i
  unfold Parisi.Local.spinProduct
  cases σ i <;> cases τ i <;> rfl

private lemma spinWeight_reindex {V : Type} [Fintype V] [DecidableEq V]
    (a z : Parisi.Noise V) (σ : Parisi.Spin V)
    (hsum : ∑ τ, Parisi.Local.spinWeight a z τ = 1) :
    ∑ τ, Parisi.Local.spinWeight a z (Parisi.Local.spinProduct σ τ) = 1 :=
  (Fintype.sum_equiv (Function.Involutive.toPerm _ (spinProduct_involutive σ))
    (fun τ => Parisi.Local.spinWeight a z (Parisi.Local.spinProduct σ τ))
    (fun τ => Parisi.Local.spinWeight a z τ) (fun _ => rfl)).trans hsum

private lemma gaugeDraw_sum_some {V : Type} [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) (f : Parisi.Noise V → ℝ) (z : Parisi.Noise V)
    (hsum : ∑ σ, Parisi.Local.spinWeight a z σ = 1) :
    ∑ τ, Parisi.gaugeDraw a (some τ) f z = Parisi.gaugeDraw a none f z := by
  simp only [Parisi.gaugeDraw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.sum_mul, ← Finset.mul_sum, spinWeight_reindex a z σ hsum, mul_one]

private lemma gaugeLikelihood_sum_some {V : Type} [Fintype V] [DecidableEq V]
    (a z : Parisi.Noise V)
    (hsum : ∑ σ, Parisi.Local.spinWeight a z σ = 1) :
    ∑ τ, Parisi.gaugeLikelihood a (some τ) z = Parisi.gaugeLikelihood a none z := by
  simp only [Parisi.gaugeLikelihood]
  rw [← Finset.mul_sum, hsum, mul_one]

public theorem GaugeSumIdentities : Parisi.GaugeSumIdentitiesStatement := by
  unfold Parisi.GaugeSumIdentitiesStatement
  intro V _ _ a hsum
  unfold Parisi.gaugeSumIdentities
  exact ⟨fun f z => gaugeDraw_sum_some a f z (hsum z),
    fun z => gaugeLikelihood_sum_some a z (hsum z)⟩

end Parisi.Gauge.Proofs
