module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch Parisi.Local

private lemma reindex_sum {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (hb : Function.Bijective (Parisi.Branch.index i)) (G : Features V → ℝ) :
    ∑ f, G f = ∑ c : Features (Outside i) ⊕ (Outside i ⊕ Unit),
      G (Parisi.Branch.index i c) :=
  (Equiv.sum_comp (Equiv.ofBijective (Parisi.Branch.index i) hb) G).symm

private lemma energy_decomp {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (i : V)
    (hb : Function.Bijective (Parisi.Branch.index i))
    (h1 : ∀ e, edgeEntry K (Parisi.Branch.oldEdge i e) =
      edgeEntry (cavityProfile K i) e)
    (h2 : ∀ j, edgeEntry K (Parisi.Branch.newEdge i j) = K i j.val)
    (σ : Spin V)
    (hs1 : ∀ e, edgeSign σ (Parisi.Branch.oldEdge i e) =
      edgeSign (Parisi.Branch.dropSite i σ) e)
    (hs2 : ∀ j, edgeSign σ (Parisi.Branch.newEdge i j) = sign (σ i) * sign (σ j.val))
    (z : Noise V) :
    profileEnergy p K z σ =
      profileEnergy p (cavityProfile K i) (fun f => z (Parisi.Branch.index i (Sum.inl f)))
          (Parisi.Branch.dropSite i σ) +
        sign (σ i) * (Real.sqrt p.γ * z (Sum.inl i) +
          incident p K i (fun j => z (Parisi.Branch.index i (Sum.inr (Sum.inl j))))
            (Parisi.Branch.dropSite i σ)) := by

  have hE1 : ∑ c : Features (Outside i),
      amplitudes p K (Parisi.Branch.index i (Sum.inl c)) *
        z (Parisi.Branch.index i (Sum.inl c)) *
        feature σ (Parisi.Branch.index i (Sum.inl c)) =
      profileEnergy p (cavityProfile K i)
        (fun f => z (Parisi.Branch.index i (Sum.inl f)))
        (Parisi.Branch.dropSite i σ) := by
    show _ = ∑ f : Features (Outside i),
      amplitudes p (cavityProfile K i) f * z (Parisi.Branch.index i (Sum.inl f)) *
        feature (Parisi.Branch.dropSite i σ) f
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases c with j | e
    · rfl
    · show Real.sqrt (p.t * edgeEntry K (Parisi.Branch.oldEdge i e)) *
          z (Parisi.Branch.index i (Sum.inl (Sum.inr e))) *
          edgeSign σ (Parisi.Branch.oldEdge i e) =
        Real.sqrt (p.t * edgeEntry (cavityProfile K i) e) *
          z (Parisi.Branch.index i (Sum.inl (Sum.inr e))) *
          edgeSign (Parisi.Branch.dropSite i σ) e
      rw [h1 e, hs1 e]

  have hJ : ∑ j : Outside i,
      amplitudes p K (Parisi.Branch.index i (Sum.inr (Sum.inl j))) *
        z (Parisi.Branch.index i (Sum.inr (Sum.inl j))) *
        feature σ (Parisi.Branch.index i (Sum.inr (Sum.inl j))) =
      sign (σ i) * incident p K i (fun j => z (Parisi.Branch.index i (Sum.inr (Sum.inl j))))
        (Parisi.Branch.dropSite i σ) := by
    show _ = sign (σ i) * ∑ j : Outside i,
      Real.sqrt (p.t * K i j.val) * z (Parisi.Branch.index i (Sum.inr (Sum.inl j))) *
        sign (σ j.val)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show Real.sqrt (p.t * edgeEntry K (Parisi.Branch.newEdge i j)) *
        z (Parisi.Branch.index i (Sum.inr (Sum.inl j))) *
        edgeSign σ (Parisi.Branch.newEdge i j) =
      sign (σ i) * (Real.sqrt (p.t * K i j.val) *
        z (Parisi.Branch.index i (Sum.inr (Sum.inl j))) * sign (σ j.val))
    rw [h2 j, hs2 j]
    ring

  have hU : ∑ a : Unit,
      amplitudes p K (Parisi.Branch.index i (Sum.inr (Sum.inr a))) *
        z (Parisi.Branch.index i (Sum.inr (Sum.inr a))) *
        feature σ (Parisi.Branch.index i (Sum.inr (Sum.inr a))) =
      sign (σ i) * (Real.sqrt p.γ * z (Sum.inl i)) := by
    rw [Fintype.sum_unique]
    show Real.sqrt p.γ * z (Sum.inl i) * sign (σ i) =
      sign (σ i) * (Real.sqrt p.γ * z (Sum.inl i))
    ring
  have hE2 : ∑ c : Outside i ⊕ Unit,
      amplitudes p K (Parisi.Branch.index i (Sum.inr c)) *
        z (Parisi.Branch.index i (Sum.inr c)) *
        feature σ (Parisi.Branch.index i (Sum.inr c)) =
      sign (σ i) * (Real.sqrt p.γ * z (Sum.inl i) +
        incident p K i (fun j => z (Parisi.Branch.index i (Sum.inr (Sum.inl j))))
          (Parisi.Branch.dropSite i σ)) := by
    rw [Fintype.sum_sum_type, hJ, hU]
    ring

  show ∑ f : Features V, amplitudes p K f * z f * feature σ f = _
  rw [reindex_sum i hb, Fintype.sum_sum_type, hE1, hE2]

public theorem BranchEnergySum : Parisi.BranchEnergySumStatement := by
  intro n x hb h1 h2 hs z σ
  exact energy_decomp x.d.p x.D.K x.i hb h1 h2 σ (hs σ).1 (hs σ).2 z

end Parisi.Branch.Proofs
