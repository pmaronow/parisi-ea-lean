module
public import Parisi.RetentionIdentity.Statements.Bounds
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Parisi
open Local

theorem riInduction_of_extend (empty : riEmptyStatement) (drop : riDropStatement)
    (extend : riExtendStatement) : riInductionStatement := by
  intro p V _ _ K hK
  suffices h : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (L : Profile W),
      ValidProfile L → Fintype.card W ≤ n → riSandwich p L from
    h _ V K hK le_rfl
  intro n
  induction n with
  | zero =>
    intro W _ _ L _ hn
    let _ : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [riSandwich, empty W p L]
  | succ n ih =>
    intro W _ _ L hL hn
    cases isEmpty_or_nonempty W with
    | inl he => simp [riSandwich, empty W p L]
    | inr hw =>
      let i := Classical.choice hw
      have d := drop W L hL i
      exact extend p W L hL i (ih (Outside i) _ d.1
        (Nat.le_of_succ_le_succ (d.2.1.trans_le hn)))

theorem riIncrementBound_of_point (base : riBaseStatement) (bar : riBarBoundsStatement)
    (firstB : riFirstBoundsStatement) (point : riIncrementPointStatement) :
    riIncrementBoundStatement := by
  intro p
  have hc := (base p).2.1
  have ht := p.ht
  refine ⟨riC p + 3 * p.t / 4 + 1, by positivity, ?_⟩
  intro V _ _ _ K hK
  have q := firstB V p K hK
  have u := bar p V K hK
  exact point _ _ _ _ _ hc ht q.1 q.2 u.1 u.2

theorem riBounds_of_leaves (fin : riFiniteStatement) (edges : riEdgesStatement)
    (square : riGaussianSquareStatement) (ell : riEllBoundsStatement) (base : riBaseStepStatement)
    (site : riSiteBoundsStepStatement) (bar : riBarBoundsStepStatement) (drop : riDropStatement)
    (ext : riExtendStepStatement) (norm : riNormalizePressureStatement)
    (point : riIncrementPointStatement) : riBoundsStatement := by
  obtain ⟨_, empty, _, _, sites, _, field⟩ := fin
  have b := base square ell
  have s := site b sites
  exact ⟨norm (riInduction_of_extend empty drop (ext drop sites s)) b,
    riIncrementBound_of_point b (bar s field) edges.2 point⟩

end Parisi
