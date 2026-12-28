module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

private theorem flip_u {d : Dim} {L : Side} (σ : Parisi.Spatial.Config d L)
    (c p : Parisi.Torus d L) (i j : ℕ) :
    Parisi.u (Parisi.Spatial.flipped σ c) i j p = Parisi.u σ i j (c - p) := rfl

private theorem reflect_sum {d : Dim} {L : Side} (s y : Parisi.Torus d L)
    (w f : Parisi.Torus d L → ℝ) :
    ∑ z, w z * f (y + (s - z)) = ∑ z, w (s - z) * f (y + z) := by
  rw [← Equiv.sum_comp (Equiv.subLeft s) (fun z => w (s - z) * f (y + z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [sub_sub_cancel]

public theorem TayGRowOdd : Parisi.TayGRowOddStatement := by
  intro d L b s hrow hw a
  have hanti : ∀ z : Parisi.Torus d L, Parisi.tayGWeight s (s - z) = -Parisi.tayGWeight s z :=
    hw.2.2
  simp only [Parisi.Spatial.IsOdd, Parisi.tayGV]
  intro σ x
  have h1 := hrow a.1 a.2 (Parisi.Spatial.flipped σ (x + x + (b + b + s))) (x + b)
  have h2 := hrow a.1 a.2 σ (x + b)
  rw [h1, h2]
  simp only [flip_u]
  have hc : ∀ z : Parisi.Torus d L, x + x + (b + b + s) - (x + b + z) = x + b + (s - z) :=
    fun z => by abel
  simp only [hc]
  rw [reflect_sum s (x + b) (Parisi.tayGWeight s) (Parisi.u σ a.1 a.2)]
  simp only [hanti, neg_mul, Finset.sum_neg_distrib]

end Parisi.TaylorExpansion.Proofs
