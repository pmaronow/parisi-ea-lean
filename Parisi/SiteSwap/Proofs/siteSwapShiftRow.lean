module
public import Parisi.SiteSwap.Statements.Moment

namespace Parisi.SiteSwap.Proofs

private theorem torusK_add (d : Parisi.Dim) (L : Parisi.Side) (a b t : Parisi.Torus d L)
    (hK : ∀ p q r : Parisi.Torus d L, Parisi.torusDist (p + r) (q + r) = Parisi.torusDist p q) :
    Parisi.torusK d L a b = Parisi.torusK d L (a + t) (b + t) := by
  unfold Parisi.torusK
  rw [hK a b t]

private theorem act_shift (d : Parisi.Dim) (L : Parisi.Side)
    (hK : ∀ p q r : Parisi.Torus d L, Parisi.torusDist (p + r) (q + r) = Parisi.torusDist p q)
    (x z : Parisi.Torus d L) (v : Parisi.Torus d L → ℝ) :
    Parisi.Spatial.act (Parisi.torusK d L) (fun w => v (w + x)) z =
      Parisi.Spatial.act (Parisi.torusK d L) v (z + x) := by
  show ∑ y, Parisi.torusK d L z y * v (y + x) = ∑ j, Parisi.torusK d L (z + x) j * v j
  calc ∑ y, Parisi.torusK d L z y * v (y + x)
      = ∑ y, Parisi.torusK d L (z + x) (y + x) * v (y + x) :=
        Finset.sum_congr rfl (fun y _ => congrArg (· * v (y + x)) (torusK_add d L z y x hK))
    _ = ∑ j, Parisi.torusK d L (z + x) j * v j :=
        Equiv.sum_comp (Equiv.addRight x) (fun j => Parisi.torusK d L (z + x) j * v j)

private theorem row_shift (d : Parisi.Dim) (L : Parisi.Side)
    (hK : ∀ p q r : Parisi.Torus d L, Parisi.torusDist (p + r) (q + r) = Parisi.torusDist p q)
    (x s : Parisi.Torus d L) (σ : Parisi.Spatial.Config d L) :
    Parisi.Spatial.row s 0 1 (fun a => σ a ∘ Equiv.addRight x) 0 =
      Parisi.Spatial.row s 0 1 σ x := by
  have h0 : Parisi.Spatial.act (Parisi.torusK d L)
      (Parisi.u (fun a => σ a ∘ Equiv.addRight x) 0 1) 0 =
      Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) (0 + x) :=
    act_shift d L hK x 0 (Parisi.u σ 0 1)
  have hs : Parisi.Spatial.act (Parisi.torusK d L)
      (Parisi.u (fun a => σ a ∘ Equiv.addRight x) 0 1) (0 + s) =
      Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) ((0 + s) + x) :=
    act_shift d L hK x (0 + s) (Parisi.u σ 0 1)
  have p0 : Parisi.u (fun a => σ a ∘ Equiv.addRight x) 0 1 0 = Parisi.u σ 0 1 (0 + x) := rfl
  have ps : Parisi.u (fun a => σ a ∘ Equiv.addRight x) 0 1 (0 + s) =
      Parisi.u σ 0 1 ((0 + s) + x) := rfl
  show (Parisi.Spatial.act (Parisi.torusK d L)
        (Parisi.u (fun a => σ a ∘ Equiv.addRight x) 0 1) 0 -
      Parisi.Spatial.act (Parisi.torusK d L)
        (Parisi.u (fun a => σ a ∘ Equiv.addRight x) 0 1) (0 + s)) +
    Parisi.torusK d L 0 s * (Parisi.u (fun a => σ a ∘ Equiv.addRight x) 0 1 0 -
      Parisi.u (fun a => σ a ∘ Equiv.addRight x) 0 1 (0 + s)) =
    (Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) x -
      Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ 0 1) (x + s)) +
    Parisi.torusK d L 0 s * (Parisi.u σ 0 1 x - Parisi.u σ 0 1 (x + s))
  rw [h0, hs, p0, ps]
  simp only [zero_add, add_comm s x]

public theorem siteSwapShiftRow : Parisi.siteSwapShiftRowStatement := by
  unfold Parisi.siteSwapShiftRowStatement
  intro d L hK x s σ
  show |Parisi.Spatial.row s 0 1 (fun a => σ a ∘ Equiv.addRight x) 0| =
    |Parisi.Spatial.row s 0 1 σ x|
  rw [row_shift d L hK x s σ]

end Parisi.SiteSwap.Proofs
