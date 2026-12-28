module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

private theorem LCOddCost_aux {d : Parisi.Dim} {L : Parisi.Side} (w : ℕ) :
    ∀ l : List (Parisi.Spatial.Atom d L), (∀ a ∈ l, a.offsets.card ≤ w) →
      (l.map (fun a => |a.scalar| * (a.offsets.card : ℝ))).sum ≤
        (l.map (fun a => |a.scalar|)).sum * (w : ℝ) := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons a l ih =>
    intro h
    have ha : (a.offsets.card : ℝ) ≤ (w : ℝ) := by
      exact_mod_cast h a (by simp)
    have hl : ∀ b ∈ l, b.offsets.card ≤ w := fun b hb => h b (by simp [hb])
    have ih' := ih hl
    have h1 : |a.scalar| * (a.offsets.card : ℝ) ≤ |a.scalar| * (w : ℝ) :=
      mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    simp only [List.map_cons, List.sum_cons, add_mul]
    linarith

public theorem LCOddCost : Parisi.LCOddCostStatement := by
  unfold Parisi.LCOddCostStatement
  intro d L ψ hψ
  unfold Parisi.LCOddCostOf Parisi.Spatial.Form.mass
  exact LCOddCost_aux ψ.width ψ.atoms hψ

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddCost : Parisi.LCOddCostStatement := Parisi.LocalChain.Proofs.LCOddCost
