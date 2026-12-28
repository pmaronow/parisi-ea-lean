module
public import Parisi.SwapRemainder.Statements.OddTools

namespace Parisi.SwapRemainder.Proofs

private theorem srOdd_abs_sum_le {d : Parisi.Dim} {L : Parisi.Side}
    (l : List (Parisi.Spatial.Atom d L)) (g : Parisi.Spatial.Atom d L → ℝ)
    (hg : ∀ a ∈ l, |g a| ≤ 1) :
    |(l.map fun a => a.scalar * g a).sum| ≤ (l.map fun a => |a.scalar|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : |g a| ≤ 1 := hg a (by simp)
    have hl : ∀ b ∈ l, |g b| ≤ 1 := fun b hb => hg b (by simp [hb])
    have h1 : |a.scalar * g a| ≤ |a.scalar| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ha
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add h1 (ih hl))

public theorem SROddForm : Parisi.SROddFormStatement := by
  intro d L F n R hSmall
  have hF : F.Valid n R ∧ F.mass ≤ 1 := hSmall
  obtain ⟨hValid, hMass⟩ := hF
  refine ⟨fun x σ τ hστ => ?_, fun σ x => ?_⟩
  · show (F.atoms.map fun a => a.scalar * a.test (Parisi.Spatial.move σ x)).sum
        = (F.atoms.map fun a => a.scalar * a.test (Parisi.Spatial.move τ x)).sum
    congr 1
    apply List.map_congr_left
    intro a ha
    rw [(hValid a ha).2.1 (Parisi.Spatial.move σ x) (Parisi.Spatial.move τ x)
      (fun i hi z _ => by
        show σ i (x + z) = τ i (x + z)
        rw [hστ i hi])]
  · have hsum := srOdd_abs_sum_le F.atoms
      (fun a => a.test (Parisi.Spatial.move σ x)) (fun a ha => (hValid a ha).1 _)
    show |(F.atoms.map fun a => a.scalar * a.test (Parisi.Spatial.move σ x)).sum| ≤ 1
    exact hsum.trans hMass

end Parisi.SwapRemainder.Proofs
