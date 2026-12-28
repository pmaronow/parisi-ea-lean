module
public import Parisi.Factor.Statements.Observables

namespace Parisi.Factor.Proofs

open MeasureTheory

private theorem finite_abs_bound {α : Type} [Finite α] (f : α → ℝ) :
    ∃ B : ℝ, ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := Finite.bddAbove_range fun x => |f x|
  exact ⟨B, fun x => hB (Set.mem_range_self x)⟩

public theorem faFiniteValue : Parisi.faFiniteValueStatement := by
  intro V _ _ n K F i hU hEval
  have hfun : Parisi.faValue K F i =
      fun σ => (fun v : Parisi.FaSigns n V => F (Parisi.faBlock K v i)) (Parisi.faU n σ) := by
    funext σ
    exact (hEval σ).symm
  unfold Parisi.faBounded
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (measurable_of_finite (fun v : Parisi.FaSigns n V => F (Parisi.faBlock K v i))).comp hU
  · obtain ⟨B, hB⟩ := finite_abs_bound (fun v : Parisi.FaSigns n V => F (Parisi.faBlock K v i))
    exact ⟨B, fun σ => by rw [hfun]; exact hB _⟩

end Parisi.Factor.Proofs
