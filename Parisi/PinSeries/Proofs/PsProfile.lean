module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

private theorem psMix_valid {V : Type} (K : Parisi.Profile V) (hK : Parisi.ValidProfile K)
    (π : Equiv.Perm V) (θ : ℝ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    Parisi.ValidProfile (fun z w => (1 - θ) * K z w + θ * K (π z) (π w)) := by
  obtain ⟨hsym, hnn, hdiag⟩ := hK
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun z w => ?_, fun z w => ?_, fun z => ?_⟩
  · show (1 - θ) * K z w + θ * K (π z) (π w) = (1 - θ) * K w z + θ * K (π w) (π z)
    rw [hsym z w, hsym (π z) (π w)]
  · exact add_nonneg (mul_nonneg (by linarith) (hnn z w)) (mul_nonneg h0 (hnn _ _))
  · show (1 - θ) * K z z + θ * K (π z) (π z) = 0
    rw [hdiag z, hdiag (π z)]
    ring

private theorem psMix_row {V : Type} [Fintype V] (K : Parisi.Profile V)
    (hK : ∀ x, ∑ y, K x y = 1) (π : Equiv.Perm V) (θ : ℝ) (z : V) :
    ∑ w, ((1 - θ) * K z w + θ * K (π z) (π w)) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Equiv.sum_comp π (K (π z)), hK z, hK (π z)]
  ring

public theorem PsProfile : Parisi.PsProfileStatement := by
  intro hT p d L x s θ hθ
  obtain ⟨hV, -, hRow, -⟩ := hT p d L
  have hK : ∀ y, ∑ z, Parisi.torusK d L y z = 1 := fun y => (hRow y).1
  exact ⟨psMix_valid (Parisi.torusK d L) hV (Equiv.swap x (x + s)) θ hθ,
    fun y => psMix_row (Parisi.torusK d L) hK (Equiv.swap x (x + s)) θ y⟩

end Parisi.PinSeries.Proofs
