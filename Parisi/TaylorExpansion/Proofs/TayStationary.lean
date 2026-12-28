module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

private theorem tay_addLeft_dist (hG : Parisi.Contracts.GeometryStatement)
    {d : Parisi.Dim} {L : Parisi.Side} (x a b : Parisi.Torus d L) :
    Parisi.torusDist ((Equiv.addLeft x : Equiv.Perm (Parisi.Torus d L)) a)
      ((Equiv.addLeft x : Equiv.Perm (Parisi.Torus d L)) b) = Parisi.torusDist a b := by
  have htr := ((hG d).2.2 L).2.2.2.2.1
  show Parisi.torusDist (x + a) (x + b) = Parisi.torusDist a b
  rw [add_comm x a, add_comm x b]
  exact htr a b x

private theorem tay_shift_expect (hG : Parisi.Contracts.GeometryStatement)
    (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (haux : Parisi.Spatial.auxFacts p d L) (i : Parisi.Spatial.System)
    (B : Finset (Parisi.Torus d L)) (q : ℕ) (f : Parisi.Spatial.Field d L)
    (hf : Parisi.Spatial.First q (fun σ => f σ 0)) (hmoves : Parisi.tayMoves f)
    (x : Parisi.Torus d L) :
    Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => f σ x) =
      Parisi.Spatial.expect p i B (fun σ => f σ 0) := by
  unfold Parisi.Spatial.auxFacts at haux
  obtain ⟨-, -, -, -, -, -, -, hsym⟩ := haux
  have h := hsym i B q (fun σ => f σ 0) hf (Equiv.addLeft x) (tay_addLeft_dist hG x)
  have hB : Parisi.Spatial.shiftPins x B =
      B.image (Equiv.addLeft x : Equiv.Perm (Parisi.Torus d L)) := rfl
  have hfun : (fun σ : Parisi.Spatial.Config d L => f σ x) =
      (fun σ : Parisi.Spatial.Config d L =>
        (fun τ : Parisi.Spatial.Config d L => f τ 0)
          (fun a => σ a ∘ (Equiv.addLeft x : Equiv.Perm (Parisi.Torus d L)))) := by
    funext σ
    exact hmoves σ x
  rw [hB, hfun]
  exact h

private theorem tay_mean_const {d : Parisi.Dim} {L : Parisi.Side} (c : ℝ) :
    Parisi.mean (fun _ : Parisi.Torus d L => c) = c := by
  have : Nonempty (Parisi.Torus d L) := ⟨fun _ => 0⟩
  have hpos : (Fintype.card (Parisi.Torus d L) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Parisi.Torus d L)).ne'
  unfold Parisi.mean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c hpos

public theorem TayStationary : Parisi.TayStationaryStatement := by
  unfold Parisi.TayStationaryStatement
  intro hG p d L haux
  unfold Parisi.tayStationary
  intro i B q f hf hmoves
  have key : ∀ x : Parisi.Torus d L,
      Parisi.Spatial.expect p i (Parisi.Spatial.shiftPins x B) (fun σ => f σ x) =
        Parisi.Spatial.expect p i B (fun σ => f σ 0) :=
    fun x => tay_shift_expect hG p d L haux i B q f hf hmoves x
  unfold Parisi.tayAverage
  simp only [key]
  exact tay_mean_const _

end Parisi.TaylorExpansion.Proofs
