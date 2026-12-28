module
public import Parisi.TaylorExpansion.Statements.Conclusion

namespace Parisi.TaylorExpansion.Proofs

private theorem wordCost_mono_const {X C : ℝ} (hX : 0 ≤ X) (hXC : X ≤ C) (n m : ℕ) :
    Parisi.Spatial.wordCost X n m ≤ Parisi.Spatial.wordCost C n m := by
  unfold Parisi.Spatial.wordCost
  exact pow_le_pow_left₀ (mul_nonneg hX (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right hXC (Nat.cast_nonneg _)) _

public theorem TayMassChange : Parisi.TayMassChangeStatement := by
  intro X C hX1 hXC8 d L E N r m n R hE
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hXC : X ≤ C := by linarith
  have hw : Parisi.Spatial.wordCost X n m ≤ Parisi.Spatial.wordCost C n m :=
    wordCost_mono_const hX0 hXC n m
  have h8 : Parisi.Spatial.wordCost (8 * X) n m ≤ Parisi.Spatial.wordCost C n m :=
    wordCost_mono_const (by linarith) hXC8 n m
  unfold Parisi.Spatial.taylorOK at hE ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hE
  exact ⟨⟨by linarith, by linarith, h3, h4⟩, h8⟩

end Parisi.TaylorExpansion.Proofs
