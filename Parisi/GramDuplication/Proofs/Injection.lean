module
public import Parisi.GramDuplication.Statements.Geometry

namespace Parisi.GramDuplication.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open Parisi.GramDuplication

public theorem Injection : Parisi.GramDuplication.InjectionStatement := by
  intro P hwe n g hg
  obtain ⟨e, he, hef⟩ :=
    OAI.IsingPerceptron.finite_permutation_extending
      (fun i : Fin n => i.val) g Fin.val_injective hg
  have hef' : ∀ i : Fin n, e i.val = g i := hef
  have hid : Measurable (fun b : OAI.IsingPerceptron.RealArray => b) := measurable_id'
  have h := (hwe e he).comp
    (u := OAI.IsingPerceptron.arrayBlock (fun b : OAI.IsingPerceptron.RealArray => b) n)
    (OAI.IsingPerceptron.measurable_arrayBlock hid n)
  have hL : (OAI.IsingPerceptron.arrayBlock (fun b : OAI.IsingPerceptron.RealArray => b) n
      ∘ realArray) = OAI.IsingPerceptron.arrayBlock realArray n := rfl
  have hR : (OAI.IsingPerceptron.arrayBlock (fun b : OAI.IsingPerceptron.RealArray => b) n
      ∘ fun ω => OAI.IsingPerceptron.permuteArray e (realArray ω))
      = fun (R : Arr) (i j : Fin n) => realArray R (g i) (g j) := by
    funext R i j
    simp only [Function.comp_apply, OAI.IsingPerceptron.arrayBlock,
      OAI.IsingPerceptron.permuteArray]
    rw [hef' i, hef' j]
  rw [hL, hR] at h
  exact h

end Parisi.GramDuplication.Proofs
