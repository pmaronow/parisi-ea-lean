module
public import Parisi.PinProducts.Statements.Integration

namespace Parisi.PinProducts.Proofs

private theorem prod_sum_mul_tilt {α : Type} [Fintype α] {j : ℕ}
    (m : α → ℝ) (t : Fin j → α → ℝ) (T : (Fin j → α) → ℝ)
    (hT : ∀ x : Fin j → α, (∏ l, t l (x l)) = T x) :
    (∏ l, ∑ a, m a * t l a) = ∑ x : Fin j → α, (∏ l, m (x l)) * T x := by
  rw [Fintype.prod_sum (fun l a => m a * t l a)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hT x, Finset.prod_mul_distrib]

public theorem PPTupleExpansion : Parisi.PPTupleExpansionStatement := by
  intro p i d L B last w j D e h1 h2
  have key := prod_sum_mul_tilt
    (fun a => Parisi.PP.mass (Parisi.PP.G p i B e) a)
    (fun l a => Parisi.PP.tilt p d (Parisi.PP.delta B (D l) a) e.1)
    (fun x => Parisi.PP.tilt p d (Parisi.PP.slope B D x) e.1)
    (fun x => h2 x)
  simp only [Parisi.PP.changed, Parisi.PP.piece, Parisi.PP.blockTerm,
    Parisi.PP.tupleMass, h1]
  rw [key]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end Parisi.PinProducts.Proofs
