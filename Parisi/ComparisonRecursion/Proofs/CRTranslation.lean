module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

private theorem crT_torusK_add {d : Dim} {L : Side} (z : Parisi.Torus d L)
    (htr : ∀ a b : Parisi.Torus d L, Parisi.torusDist (a + z) (b + z) = Parisi.torusDist a b)
    (a b : Parisi.Torus d L) :
    Parisi.torusK d L (a + z) (b + z) = Parisi.torusK d L a b := by
  simp only [Parisi.torusK, htr a b]

private theorem crT_high_add {d : Dim} {L : Side} (a b z : Parisi.Torus d L) :
    Parisi.Spatial.high d L (a + z) (b + z) = Parisi.Spatial.high d L a b := by
  simp only [Parisi.Spatial.high, add_sub_add_right_eq_sub]

private theorem crT_identity_add {d : Dim} {L : Side} (a b z : Parisi.Torus d L) :
    Parisi.Spatial.identity d L (a + z) (b + z) = Parisi.Spatial.identity d L a b := by
  simp only [Parisi.Spatial.identity, add_left_inj]

private theorem crT_low_add {d : Dim} {L : Side} (a b z : Parisi.Torus d L) :
    Parisi.Spatial.low d L (a + z) (b + z) = Parisi.Spatial.low d L a b := by
  show Parisi.Spatial.identity d L (a + z) (b + z) - Parisi.Spatial.high d L (a + z) (b + z) =
    Parisi.Spatial.identity d L a b - Parisi.Spatial.high d L a b
  rw [crT_identity_add a b z, crT_high_add a b z]

private theorem crT_mul_add {d : Dim} {L : Side} (z a b : Parisi.Torus d L)
    (hK : ∀ u v : Parisi.Torus d L, Parisi.torusK d L (u + z) (v + z) = Parisi.torusK d L u v) :
    Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) (a + z) (b + z) =
      Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) a b := by
  show ∑ w, Parisi.torusK d L (a + z) w * Parisi.Spatial.low d L w (b + z) =
    ∑ w, Parisi.torusK d L a w * Parisi.Spatial.low d L w b
  calc ∑ w, Parisi.torusK d L (a + z) w * Parisi.Spatial.low d L w (b + z)
      = ∑ u, Parisi.torusK d L (a + z) (u + z) * Parisi.Spatial.low d L (u + z) (b + z) :=
        (Equiv.sum_comp (Equiv.addRight z)
          (fun w => Parisi.torusK d L (a + z) w * Parisi.Spatial.low d L w (b + z))).symm
    _ = ∑ u, Parisi.torusK d L a u * Parisi.Spatial.low d L u b := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hK, crT_low_add]

public theorem CRTranslation : Parisi.CRTranslationStatement := by
  intro hG d L s x y z
  have htr : ∀ a b : Parisi.Torus d L,
      Parisi.torusDist (a + z) (b + z) = Parisi.torusDist a b :=
    fun a b => ((hG d).2.2 L).2.2.2.2.1 a b z
  have hK : ∀ u v : Parisi.Torus d L,
      Parisi.torusK d L (u + z) (v + z) = Parisi.torusK d L u v :=
    fun u v => crT_torusK_add z htr u v
  simp only [Parisi.Spatial.convolve, Bool.false_eq_true, ↓reduceIte]
  rw [crT_mul_add z x y hK, crT_identity_add x y z]

end Parisi.ComparisonRecursion.Proofs
