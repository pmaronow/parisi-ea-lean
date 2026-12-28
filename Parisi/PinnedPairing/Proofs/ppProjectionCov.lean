module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

private theorem act_translate {d : Parisi.Dim} {L : Parisi.Side}
    (A : Parisi.Spatial.Mat d L)
    (hA : ∀ x y z : Parisi.Torus d L, A (x + z) (y + z) = A x y)
    (V : Parisi.Spatial.Vec d L) (c z : Parisi.Torus d L) :
    Parisi.Spatial.act A (fun y => V (c + y)) z = Parisi.Spatial.act A V (c + z) := by
  have h1 : ∀ y : Parisi.Torus d L, A z y = A (c + z) (c + y) := by
    intro y
    rw [← hA z y c, add_comm z c, add_comm y c]
  show ∑ y, A z y * V (c + y) = ∑ y, A (c + z) y * V y
  calc ∑ y, A z y * V (c + y) = ∑ y, A (c + z) (c + y) * V (c + y) :=
        Finset.sum_congr rfl fun y _ => by rw [h1 y]
    _ = ∑ w, A (c + z) w * V w :=
        Fintype.sum_equiv (Equiv.addLeft c) _ _ fun _ => rfl

private theorem torusK_invariant {d : Parisi.Dim} {L : Parisi.Side}
    (hD : ∀ a x y : Parisi.Torus d L, Parisi.torusDist (a + x) (a + y) = Parisi.torusDist x y) :
    ∀ x y z : Parisi.Torus d L, Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y := by
  intro x y z
  simp only [Parisi.torusK]
  rw [add_comm x z, add_comm y z, hD z x y]

private theorem raw_move {d : Parisi.Dim} {L : Parisi.Side} (s : Parisi.Torus d L) (a b : ℕ)
    (σ : Parisi.Spatial.Config d L) (c : Parisi.Torus d L)
    (hK : ∀ x y z : Parisi.Torus d L, Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y) :
    Parisi.Spatial.raw s a b (Parisi.Spatial.move σ c) =
      fun y => Parisi.Spatial.raw s a b σ (c + y) := by
  funext y
  have hU : Parisi.u (Parisi.Spatial.move σ c) a b = fun x => Parisi.u σ a b (c + x) := rfl
  have hA := act_translate (Parisi.torusK d L) hK (Parisi.u σ a b) c
  show Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u (Parisi.Spatial.move σ c) a b) y
      - Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u (Parisi.Spatial.move σ c) a b) (y + s)
      = Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a b) (c + y)
      - Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a b) (c + y + s)
  rw [hU, hA y, hA (y + s), add_assoc]

private theorem raw_first {d : Parisi.Dim} {L : Parisi.Side} (s : Parisi.Torus d L)
    (a b n : ℕ) (ha : a < n) (hb : b < n) (σ τ : Parisi.Spatial.Config d L)
    (h : ∀ i < n, σ i = τ i) : Parisi.Spatial.raw s a b σ = Parisi.Spatial.raw s a b τ := by
  have hu : Parisi.u σ a b = Parisi.u τ a b := by
    funext x
    unfold Parisi.u
    rw [h a ha, h b hb]
  show Parisi.Spatial.diff s (Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a b))
      = Parisi.Spatial.diff s (Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u τ a b))
  rw [hu]

private theorem first_part {d : Parisi.Dim} {L : Parisi.Side} (M : Parisi.Spatial.Mat d L)
    (s : Parisi.Torus d L) (a b n : ℕ) (ha : a < n) (hb : b < n) :
    Parisi.Spatial.FieldFirst n (fun σ => Parisi.Spatial.act M (Parisi.Spatial.raw s a b σ)) := by
  intro x σ τ h
  show Parisi.Spatial.act M (Parisi.Spatial.raw s a b σ) x
      = Parisi.Spatial.act M (Parisi.Spatial.raw s a b τ) x
  rw [raw_first s a b n ha hb σ τ h]

private theorem second_part {d : Parisi.Dim} {L : Parisi.Side} (M : Parisi.Spatial.Mat d L)
    (s : Parisi.Torus d L) (a b : ℕ)
    (hK : ∀ x y z : Parisi.Torus d L, Parisi.torusK d L (x + z) (y + z) = Parisi.torusK d L x y)
    (hM : ∀ x y z : Parisi.Torus d L, M (x + z) (y + z) = M x y)
    (σ : Parisi.Spatial.Config d L) (c x : Parisi.Torus d L) :
    Parisi.Spatial.act M (Parisi.Spatial.raw s a b (Parisi.Spatial.move σ c)) x
      = Parisi.Spatial.act M (Parisi.Spatial.raw s a b σ) (c + x) := by
  rw [raw_move s a b σ c hK]
  exact act_translate M hM (Parisi.Spatial.raw s a b σ) c x

public theorem ppProjectionCov : Parisi.ppProjectionCovStatement := by
  intro d L s a b n M hG hP ha hb
  obtain ⟨-, -, -, hD, -⟩ := hG
  obtain ⟨-, -, -, hM, -, -⟩ := hP
  have hK := torusK_invariant hD
  unfold Parisi.ppCov
  exact ⟨first_part M s a b n ha hb, fun σ c x => second_part M s a b hK hM σ c x⟩

end Parisi.PinnedPairing.Proofs
