module
public import Parisi.WindowCoupling.Statements.Labels

namespace Parisi.WindowCoupling.Proofs

private theorem pairFun_measurable {V : Type} [Fintype V]
    (F : Parisi.Spin V → Parisi.Spin V → ℝ) :
    Measurable (fun p : Parisi.Spin V × Parisi.Spin V => F p.1 p.2) :=
  measurable_of_finite _

private theorem pairFun_bound {V : Type} [Fintype V]
    (F : Parisi.Spin V → Parisi.Spin V → ℝ) :
    ∃ C : ℝ, ∀ p : Parisi.Spin V × Parisi.Spin V, ‖F p.1 p.2‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Set.finite_range (fun p : Parisi.Spin V × Parisi.Spin V => ‖F p.1 p.2‖)).bddAbove
  exact ⟨C, fun p => hC (Set.mem_range_self p)⟩

public theorem WCPairBound : Parisi.WCPairBoundStatement := by
  intro V _ F i j
  constructor
  · have hpair : Measurable (fun σ : ℕ → Parisi.Spin V => (σ i, σ j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact (pairFun_measurable F).comp hpair
  · obtain ⟨C, hC⟩ := pairFun_bound F
    exact ⟨C, fun σ => hC (σ i, σ j)⟩

end Parisi.WindowCoupling.Proofs
