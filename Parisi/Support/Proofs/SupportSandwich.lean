module
public import Parisi.Support.Statements.Atom

namespace Parisi.Support.Proofs

open MeasureTheory

private theorem indicator_one_le_of_eq_one_on
    (A : Set (Law Signed))
    (Z : Law Signed → ℝ) (hZ01 : ∀ G, 0 ≤ Z G ∧ Z G ≤ 1) (hZA : ∀ G ∈ A, Z G = 1) :
    A.indicator (fun _ => (1 : ℝ)) ≤ Z := by
  intro G
  by_cases hG : G ∈ A
  · rw [Set.indicator_of_mem hG, hZA G hG]
  · rw [Set.indicator_of_notMem hG]
    exact (hZ01 G).1

public theorem SupportSandwich : Parisi.SupportSandwichStatement := by
  intro Q A hA Z hZint hZ01 hZA
  have hone : Integrable (fun _ : Law Signed => (1 : ℝ)) Q.toMeasure := integrable_const 1
  have hind : Integrable (A.indicator (fun _ : Law Signed => (1 : ℝ))) Q.toMeasure :=
    hone.indicator hA
  have hmass : ∫ G, A.indicator (fun _ : Law Signed => (1 : ℝ)) G ∂Q.toMeasure
      = Q.toMeasure.real A := by
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  constructor
  · rw [← hmass]
    exact integral_mono hind hZint (indicator_one_le_of_eq_one_on A Z hZ01 hZA)
  · have hup : ∫ G, Z G ∂Q.toMeasure ≤ ∫ _G, (1 : ℝ) ∂Q.toMeasure :=
      integral_mono hZint hone (fun G => (hZ01 G).2)
    simpa using hup

end Parisi.Support.Proofs

public theorem Parisi.SupportSandwich : Parisi.SupportSandwichStatement :=
  Parisi.Support.Proofs.SupportSandwich
