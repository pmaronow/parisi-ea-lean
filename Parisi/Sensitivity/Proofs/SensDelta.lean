module
public import Parisi.Sensitivity.Statements.Path

namespace Parisi.Sensitivity.Proofs

open Parisi Parisi.Local

private theorem sensLine_zero_gen {V : Type} (A D : Noise V) : sensLine A D 0 = A := by
  funext j
  simp only [sensLine, zero_mul, add_zero]

private theorem sensLine_one_gen {V : Type} (A B : Noise V) :
    sensLine A (B - A) 1 = B := by
  funext j
  simp only [sensLine, one_mul, Pi.sub_apply]
  ring

private theorem amp_site {V : Type} (p : Parameters) (K : Profile V) (i : V) :
    amplitudes p K (Sum.inl i) = Real.sqrt p.γ := rfl

private theorem sqNorm_delta_eq {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K K' : Profile V) :
    sqNorm (amplitudes p K' - amplitudes p K) = amplitudeCost p K K' := by
  unfold sqNorm amplitudeCost
  rw [Fintype.sum_sum_type]
  have hsite : ∑ i : V, ((amplitudes p K' - amplitudes p K) (Sum.inl i)) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [amp_site]
  rw [hsite, zero_add]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.sub_apply]
  ring

private theorem amplitudeCost_nonneg_gen {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K K' : Profile V) : 0 ≤ amplitudeCost p K K' := by
  unfold amplitudeCost
  exact Finset.sum_nonneg fun e _ => sq_nonneg _

private theorem sensDelta_proof : Parisi.SensDeltaStatement := by
  intro p V _ _ K K'
  unfold sensDelta
  exact ⟨sensLine_zero_gen _ _, sensLine_one_gen _ _,
    sqNorm_delta_eq p K K', amplitudeCost_nonneg_gen p K K'⟩

public theorem SensDelta : Parisi.SensDeltaStatement := sensDelta_proof

end Parisi.Sensitivity.Proofs
