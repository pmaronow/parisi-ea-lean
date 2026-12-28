module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

private theorem lcOddGrow_mass_cons {X : Type} (x : ℝ) (c : X) (l : List (ℝ × X)) :
    Parisi.Spatial.mass ((x, c) :: l) = |x| + Parisi.Spatial.mass l := by
  simp [Parisi.Spatial.mass]

private theorem lcOddGrow_eval_cons {X : Type} (x : ℝ) (c : X) (l : List (ℝ × X))
    (f : X → ℝ) :
    Parisi.Spatial.evalList ((x, c) :: l) f = x * f c + Parisi.Spatial.evalList l f := by
  simp [Parisi.Spatial.evalList]

private theorem lcOddGrow_card {X : Type} [DecidableEq X] (b : X) (U : Finset X)
    (hb : b ∉ U) :
    ((insert b U).card : ℝ) = (U.card : ℝ) + 1 := by
  rw [Finset.card_insert_of_notMem hb, Nat.cast_add_one]

public theorem LCOddGrow : Parisi.LCOddGrowStatement := by
  unfold Parisi.LCOddGrowStatement
  intro d L n R w a r b U hb hrep hcase
  have hcard := lcOddGrow_card b U hb
  unfold Parisi.LCOddRep at hrep ⊢
  obtain ⟨l, hmass, heval, hgood⟩ := hrep
  rcases hcase with heq | ⟨u, hu, hval⟩
  · refine ⟨l, ?_, ?_, hgood⟩
    · rw [hcard, mul_add, mul_one]
      linarith [abs_nonneg a.scalar]
    · intro σ y
      rw [heq]
      exact heval σ y
  · refine ⟨(a.scalar, u) :: l, ?_, ?_, ?_⟩
    · rw [lcOddGrow_mass_cons, hcard, mul_add, mul_one]
      linarith [hmass]
    · intro σ y
      rw [lcOddGrow_eval_cons, hval, heval σ y]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hu
      · exact hgood t ht'

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddGrow : Parisi.LCOddGrowStatement :=
  Parisi.LocalChain.Proofs.LCOddGrow
