module
public import Parisi.CascadeSamples.Statements.Sampling

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory Parisi.Cascade Parisi.Contracts OAI.IsingPerceptron

private lemma measurable_signed_depth (r : ℕ) (q : Fin (r+1) → UnitQ) :
    Measurable (fun p : Branches r × Branches r => signed (depthValue q p.1 p.2)) :=
  measurable_of_countable _

private lemma measurable_pair_coord (r : ℕ) (i j : ℕ) :
    Measurable (fun α : ℕ → Branches r => (α i, α j)) :=
  Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)

private lemma measurable_entry (r : ℕ) (q : Fin (r+1) → UnitQ) (i j : ℕ) :
    Measurable (fun α : ℕ → Branches r =>
      if i = j then signed 1 else signed (depthValue q (α i) (α j))) := by
  by_cases h : i = j
  · simp only [h, ↓reduceIte]
    exact measurable_const
  · simp only [h, ↓reduceIte]
    exact Measurable.comp (g := fun p : Branches r × Branches r => signed (depthValue q p.1 p.2))
      (f := fun α : ℕ → Branches r => (α i, α j))
      (measurable_signed_depth r q) (measurable_pair_coord r i j)

public theorem Readable : Parisi.CascadeSamples.ReadableStatement := by
  intro r q
  unfold leafArray
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_entry r q i j

end Parisi.CascadeSamples.Proofs
