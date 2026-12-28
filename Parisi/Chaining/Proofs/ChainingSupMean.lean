module
public import Parisi.Chaining.Statements.Bounds

namespace Parisi.Chaining.Proofs
open MeasureTheory

private lemma coord_le_sup {Ω I : Type} [Fintype I] (X : I → Ω → ℝ) (i : I) (x : Ω) :
    X i x ≤ ⨆ j, X j x :=
  le_ciSup (Set.finite_range (fun j => X j x)).bddAbove i

private lemma sup_eq_coord_of_subsingleton {Ω I : Type} [Fintype I] [Subsingleton I]
    (X : I → Ω → ℝ) (i : I) (x : Ω) :
    ⨆ j, X j x = X i x := by
  have : Nonempty I := ⟨i⟩
  refine le_antisymm (ciSup_le fun j => ?_) (coord_le_sup X i x)
  exact le_of_eq (congrArg (fun k => X k x) (Subsingleton.elim j i))

public theorem ChainingSupMean : Parisi.ChainingSupMeanStatement := by
  intro Ω I _ _ _ P X hint hmean hsup
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨?_, ?_⟩
  · have hle : ∫ x, X i x ∂P.toMeasure ≤ ∫ x, ⨆ j, X j x ∂P.toMeasure :=
      integral_mono (hint i) hsup (fun x => coord_le_sup X i x)
    rw [hmean i] at hle
    exact hle
  · intro hs
    have hae : (fun x => ⨆ j, X j x) =ᵐ[P.toMeasure] (fun x => X i x) :=
      Filter.Eventually.of_forall (fun x => sup_eq_coord_of_subsingleton X i x)
    rw [integral_congr_ae hae]
    exact hmean i

end Parisi.Chaining.Proofs
