module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

private theorem oiT_torusDist_addLeft (d : Parisi.Dim) (L : Parisi.Side)
    (a x y : Parisi.Torus d L) :
    Parisi.torusDist (a + x) (a + y) = Parisi.torusDist x y := by
  unfold Parisi.torusDist
  simp only [Pi.add_apply, add_sub_add_left_eq_sub]

private theorem oiT_first_abs (d : Parisi.Dim) (L : Parisi.Side) (n : ℕ)
    (f : Parisi.Spatial.Test d L) (hf : Parisi.Spatial.First n f) :
    Parisi.Spatial.First n (fun σ => |f σ|) := by
  intro σ τ h
  show |f σ| = |f τ|
  rw [hf σ τ h]

private theorem oiT_expect_translate (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (haux : Parisi.Spatial.auxFacts p d L) (i : Parisi.Spatial.System) (n : ℕ)
    (F : Parisi.Spatial.Test d L) (hF : Parisi.Spatial.First n F) (a : Parisi.Torus d L) :
    Parisi.Spatial.expect p i ∅ (fun σ => F (Parisi.Spatial.move σ a)) =
      Parisi.Spatial.expect p i ∅ F := by
  unfold Parisi.Spatial.auxFacts at haux
  obtain ⟨-, -, -, -, -, -, -, hperm⟩ := haux
  have h := hperm i ∅ n F hF (Equiv.addLeft a)
    (fun x y => oiT_torusDist_addLeft d L a x y)
  rw [Finset.image_empty] at h
  exact h

public theorem OiTInvariant : Parisi.oiTInvariantStatement := by
  unfold Parisi.oiTInvariantStatement
  intro p d L haux i n Z hZ hmove
  have hpt : ∀ x : Parisi.Torus d L,
      Parisi.Spatial.expect p i ∅ (fun σ => |Z σ x|) =
        Parisi.Spatial.expect p i ∅ (fun σ => |Z σ 0|) := by
    intro x
    have hfun : (fun σ => |Z σ x|) = (fun σ => |Z (Parisi.Spatial.move σ x) 0|) := by
      funext σ
      rw [hmove σ x]
    have hF : Parisi.Spatial.First n (fun σ => |Z σ 0|) :=
      oiT_first_abs d L n (fun σ => Z σ 0) (hZ 0)
    have h := oiT_expect_translate p d L haux i n (fun σ => |Z σ 0|) hF x
    exact (congrArg (fun F => Parisi.Spatial.expect p i ∅ F) hfun).trans h
  have hsum : ∑ x : Parisi.Torus d L, Parisi.Spatial.expect p i ∅ (fun σ => |Z σ x|) =
      (Fintype.card (Parisi.Torus d L) : ℝ) * Parisi.Spatial.expect p i ∅ (fun σ => |Z σ 0|) := by
    simp only [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Parisi.Torus d L) : ℝ) ≠ 0 := by
    have hpos := Fintype.card_pos (α := Parisi.Torus d L)
    exact_mod_cast hpos.ne'
  unfold Parisi.mean
  rw [hsum, mul_div_cancel_left₀ _ hc]

end Parisi.OddIteration.Proofs
