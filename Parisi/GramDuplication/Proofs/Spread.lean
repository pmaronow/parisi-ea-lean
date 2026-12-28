module
public import Parisi.GramDuplication.Statements.Geometry

namespace Parisi.GramDuplication.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron

private theorem spread_pair_of_ident {P : Law Arr}
    (hid : ∀ g : Fin 2 → ℕ, Function.Injective g →
      IdentDistrib (arrayBlock realArray 2)
        (fun (R : Arr) i j => realArray R (g i) (g j)) P.toMeasure P.toMeasure)
    (h01 : ∀ᵐ R ∂P.toMeasure, 0 ≤ (R 0 1).val)
    (i j : ℕ) (hij : i ≠ j) :
    ∀ᵐ R ∂P.toMeasure, 0 ≤ (R i j).val := by
  let g : Fin 2 → ℕ := ![i, j]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g]
  have hmeas : MeasurableSet {b : Fin 2 → Fin 2 → ℝ | 0 ≤ b 0 1} :=
    measurableSet_le measurable_const (by fun_prop)
  have hh : ∀ᵐ R ∂P.toMeasure,
      arrayBlock realArray 2 R ∈ {b : Fin 2 → Fin 2 → ℝ | 0 ≤ b 0 1} := by
    filter_upwards [h01] with R hR
    exact hR
  have hk := (hid g hg).ae_mem_snd hmeas hh
  filter_upwards [hk] with R hR
  simpa [g, realArray] using hR

public theorem Spread : Parisi.GramDuplication.SpreadStatement := by
  unfold Parisi.GramDuplication.SpreadStatement
  intro P hid hdiag h01
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · subst hij
    filter_upwards [hdiag] with R hR
    simp [hR]
  · exact spread_pair_of_ident hid h01 i j hij

end Parisi.GramDuplication.Proofs
