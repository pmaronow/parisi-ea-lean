module
public import Parisi.Typical.Statements.Empirical

namespace Parisi.Typical.Proofs

open Filter Topology

public theorem TypicalClosedTransfer : Parisi.TypicalClosedTransferStatement := by
  intro p C D Θ hmetr hvan s hs hmem x hx
  by_contra hxs

  obtain ⟨f, hf0, hf1, hfI⟩ :=
    exists_continuous_zero_one_of_isClosed hs isClosed_singleton
      (Set.disjoint_singleton_right.2 hxs)
  have hnonneg : ∀ y, 0 ≤ f y := fun y => (hfI y).1

  have hzero : ∀ n, Parisi.mean (fun i => f (Parisi.Typical.vertex p C (D n) i)) = 0 := by
    intro n
    have h0 : ∀ i, f (Parisi.Typical.vertex p C (D n) i) = 0 := fun i => by
      simpa using hf0 (hmem n i)
    unfold Parisi.mean
    simp [h0]
  have hfun : (fun n => Parisi.mean (fun i => f (Parisi.Typical.vertex p C (D n) i)))
      = fun _ => (0 : ℝ) := funext hzero
  have hlim : Tendsto (fun n => Parisi.mean (fun i => f (Parisi.Typical.vertex p C (D n) i)))
      atTop (𝓝 0) := by
    rw [hfun]
    exact tendsto_const_nhds

  have hfx : f x = 0 := hvan f f.continuous hnonneg hlim x hx
  have h1 : f x = 1 := by simpa using hf1 (Set.mem_singleton x)
  rw [h1] at hfx
  exact one_ne_zero hfx

end Parisi.Typical.Proofs
