module
public import Parisi.Replicas.Statements.Observables

public section
namespace Parisi

theorem repWindowValue_of_bound (bound : RepWindowBoundStatement) : RepWindowValueStatement := by
  intro V A σ i j
  have hm : (∑ x ∈ A.val, u σ i j x) / (A.val.card : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (bound V A σ i j)
  exact congrArg Subtype.val (Set.projIcc_of_mem (hm.1.trans hm.2) hm)

theorem repDiagonal_of_value (val : RepWindowValueStatement) : RepDiagonalStatement := by
  intro V A σ i
  have hu (x : V) : u σ i i x = 1 := by
    unfold u sign
    cases σ i x <;> simp
  rw [val V A σ i i]
  have hp : 0 < (A.val.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr A.property)
  simp [hu, hp.ne']

theorem repGram_of_expand (expand : RepGramExpandStatement) (sq : RepGramSquareStatement) :
    RepGramStatement := by
  intro V _ w σ n a
  rw [expand V w σ n a]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact congrArg (w x * ·) (sq n a (fun i => sign (σ i.val x)))

theorem repObservables_of_parts (bound : RepWindowBoundStatement)
    (cont : RepWindowContinuousStatement) (expand : RepGramExpandStatement)
    (sq : RepGramSquareStatement) : RepObservablesStatement :=
  have val := repWindowValue_of_bound bound
  ⟨cont, val, repDiagonal_of_value val, repGram_of_expand expand sq⟩

end Parisi
