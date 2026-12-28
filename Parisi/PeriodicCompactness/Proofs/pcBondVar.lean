module
public import Parisi.PeriodicCompactness.Statements.Coordinates

namespace Parisi.PeriodicCompactness.Proofs

private theorem pcVar_pair_aux {d : Dim} {V : Type} [AddCommGroup V] (p : Parameters)
    (s : Axis d → V) (K : V → ℝ) (h : PcDirections s K) (x : V) (i : Axis d) :
    pcVar p K (pcIndex h (x, some i)) = (p.t / (2 * d.val)).toNNReal := by
  show Real.toNNReal (p.t * K ((Quot.out (pcPair s (x, i))).2 - (Quot.out (pcPair s (x, i))).1))
    = (p.t / (2 * d.val)).toNNReal
  have hout : Sym2.mk (Quot.out (pcPair s (x, i))).1 (Quot.out (pcPair s (x, i))).2
      = Sym2.mk x (x + s i) :=
    Quot.out_eq (pcPair s (x, i))
  generalize Quot.out (pcPair s (x, i)) = q at hout ⊢
  have hK : K (q.2 - q.1) = (2 * (d.val : ℝ))⁻¹ := by
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, show x + s i - x = s i by abel]
      exact h.pos i
    · rw [h1, h2, show x - (x + s i) = -s i by abel]
      exact h.neg i
  rw [hK, div_eq_mul_inv]

public theorem pcBondVar : Parisi.pcBondVarStatement := by
  intro p d V _ s K h x i
  exact pcVar_pair_aux p s K h x i

end Parisi.PeriodicCompactness.Proofs
