module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private theorem sum_rem_expand {X : Type} [Fintype X] (μ D T : X → ℝ) (m s : ℝ) (n : ℕ) :
    ∑ x, μ x * (D x - 1 - s * (T x - n * m)) =
      ∑ x, μ x * D x - ∑ x, μ x - s * (∑ x, μ x * T x - n * m * ∑ x, μ x) := by
  have h : ∀ x, μ x * (D x - 1 - s * (T x - n * m)) =
      μ x * D x - μ x - s * (μ x * T x) + (s * n * m) * μ x := fun x => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

public theorem BranchSigned : Parisi.BranchSignedStatement := by
  intro X _ n w M hf s hs
  obtain ⟨hpr, hm0, htail, hd⟩ := hf
  obtain ⟨_, hD⟩ := hd s hs
  have hsum : ∑ x, mass (n := n) w x = 1 := hpr.2
  have hD' : ∑ u, mass (n := n) w u * dens M (avg w M) s u = 1 / (1 + s * avg w M) := hD
  have ht' : ∑ u, mass (n := n) w u * tail M u = ((n : ℝ) - 1) * avg w M := htail
  have hpos : 0 < 1 + s * avg w M := by
    have := mul_nonneg hs hm0
    linarith
  have hne : 1 + s * avg w M ≠ 0 := hpos.ne'
  have e : avg (mass (n := n) w) (rem M (avg w M) s) =
      ∑ u, mass (n := n) w u * dens M (avg w M) s u - ∑ u, mass (n := n) w u
        - s * (∑ u, mass (n := n) w u * tail M u - n * avg w M * ∑ u, mass (n := n) w u) :=
    sum_rem_expand (mass (n := n) w) (dens M (avg w M) s) (tail M) (avg w M) s n
  rw [e, hD', ht', hsum]
  field_simp
  ring

end Parisi.Branch.Proofs
