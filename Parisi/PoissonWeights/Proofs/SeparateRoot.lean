module
public import Parisi.PoissonWeights.Statements.Forest

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory OAI.IsingPerceptron

private lemma separateRoot_family (r : ℕ) (m : Fin (r+1) → ℝ) :
    (fun j : Option (Parisi.PoissonWeights.ChildIndex r) =>
        (Parisi.Cascade.arrivals (m (Parisi.PoissonWeights.place r j).1)).toMeasure) =
      fun j => j.elim (Parisi.Cascade.arrivals (m 0)).toMeasure
        (fun p : Parisi.PoissonWeights.ChildIndex r =>
          (Parisi.Cascade.arrivals (Fin.tail m p.2.2.1)).toMeasure) := by
  funext j
  cases j with
  | none => rfl
  | some p =>
    obtain ⟨n, k, v⟩ := p
    rfl

private lemma separateRoot_measurable (r : ℕ) :
    Measurable (fun g : Option (Parisi.PoissonWeights.ChildIndex r) → Parisi.Cascade.Cloud =>
      (g none, fun p => g (some p))) :=
  Measurable.prodMk (measurable_pi_apply none)
    (Measurable.of_eval (fun p => measurable_pi_apply (some p)))

public theorem SeparateRoot : Parisi.PoissonWeights.SeparateRootStatement := by
  intro r m
  have hsplit := infinitePi_option_split (Parisi.Cascade.arrivals (m 0)).toMeasure
    (fun p : Parisi.PoissonWeights.ChildIndex r =>
      (Parisi.Cascade.arrivals (Fin.tail m p.2.2.1)).toMeasure)
  refine ⟨separateRoot_measurable r, ?_⟩
  rw [separateRoot_family r m]
  exact hsplit

end Parisi.PoissonWeights.Proofs
