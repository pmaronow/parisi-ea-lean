module
public import Parisi.Factor.Statements.Field

namespace Parisi.Factor.Proofs

private lemma faField_site_bound {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (M : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : Noise V)
    (hψ : Parisi.faRealLip M ψ) (i : V) :
    ((Parisi.faField p K ψ x - Parisi.faField p K ψ y) i) ^ 2 ≤
      M ^ 2 * (p.γ * (x - y) (Sum.inl i) ^ 2 +
        (Parisi.faY p K x i - Parisi.faY p K y i) ^ 2) := by
  have h := hψ (Real.sqrt p.γ * x (Sum.inl i)) (Parisi.faY p K x i)
    (Real.sqrt p.γ * y (Sum.inl i)) (Parisi.faY p K y i)
  have e : (Real.sqrt p.γ * x (Sum.inl i) - Real.sqrt p.γ * y (Sum.inl i)) ^ 2
      = p.γ * (x - y) (Sum.inl i) ^ 2 := by
    rw [Pi.sub_apply, ← mul_sub, mul_pow, Real.sq_sqrt p.hγ.le]
  calc ((Parisi.faField p K ψ x - Parisi.faField p K ψ y) i) ^ 2
      = (ψ (Real.sqrt p.γ * x (Sum.inl i)) (Parisi.faY p K x i)
          - ψ (Real.sqrt p.γ * y (Sum.inl i)) (Parisi.faY p K y i)) ^ 2 := rfl
    _ ≤ M ^ 2 * ((Real.sqrt p.γ * x (Sum.inl i) - Real.sqrt p.γ * y (Sum.inl i)) ^ 2
          + (Parisi.faY p K x i - Parisi.faY p K y i) ^ 2) := h
    _ = M ^ 2 * (p.γ * (x - y) (Sum.inl i) ^ 2 +
          (Parisi.faY p K x i - Parisi.faY p K y i) ^ 2) := by rw [e]

public theorem faFieldSum : Parisi.faFieldSumStatement := by
  intro V _ _ p K M ψ x y hψ
  show ∑ i, ((Parisi.faField p K ψ x - Parisi.faField p K ψ y) i) ^ 2 ≤ _
  calc ∑ i, ((Parisi.faField p K ψ x - Parisi.faField p K ψ y) i) ^ 2
      ≤ ∑ i : V, M ^ 2 * (p.γ * (x - y) (Sum.inl i) ^ 2 +
          (Parisi.faY p K x i - Parisi.faY p K y i) ^ 2) :=
        Finset.sum_le_sum fun i _ => faField_site_bound p K M ψ x y hψ i
    _ = M ^ 2 * (p.γ * ∑ i : V, (x - y) (Sum.inl i) ^ 2 +
          ∑ i : V, (Parisi.faY p K x i - Parisi.faY p K y i) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

end Parisi.Factor.Proofs
