module
public import Parisi.Coherence.Statements.Transport

namespace Parisi
open Spatial

private theorem torusK_translate (d : Dim) (L : Side) (x y t : Torus d L)
    (hK : ∀ x y t : Torus d L, torusDist (x+t) (y+t) = torusDist x y) :
    torusK d L x y = torusK d L (x+t) (y+t) := by
  unfold torusK
  rw [hK x y t]

private theorem act_translate (d : Dim) (L : Side) (t : Torus d L) (σ : Config d L) (a b : ℕ)
    (x : Torus d L)
    (hK : ∀ x y t : Torus d L, torusDist (x+t) (y+t) = torusDist x y) :
    act (torusK d L) (u (fun k => σ k ∘ Equiv.addRight t) a b) x =
      act (torusK d L) (u σ a b) (x + t) := by
  unfold act
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
  intro y
  rw [torusK_translate d L x y t hK]
  rfl

public theorem CoherenceShift : CoherenceShiftStatement := by
  intro d L hK s x t i j σ
  simp only [raw, diff]
  rw [act_translate d L t σ i j x hK, act_translate d L t σ i j (x + s) hK,
    add_right_comm x s t]

end Parisi

namespace Parisi.Coherence.Proofs

public theorem CoherenceShift : Parisi.CoherenceShiftStatement :=
  _root_.Parisi.CoherenceShift

end Parisi.Coherence.Proofs
