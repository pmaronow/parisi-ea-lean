module
public import Parisi.DiracTests.Statements.Entry

namespace Parisi.DiracTests.Proofs

open MeasureTheory

private lemma dirac_meas_coord (i j : ℕ) : Measurable (fun R : Arr => R i j) := by
  have h1 : Measurable (fun R : Arr => R i) := measurable_pi_apply i
  exact (measurable_pi_apply j).comp h1

private lemma dirac_meas_perm (e : Equiv.Perm ℕ) :
    Measurable (fun (R : Arr) (i j : ℕ) => R (e i) (e j)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => dirac_meas_coord (e i) (e j)

private lemma dirac_perm_pair (i j : ℕ) (hij : i ≠ j) :
    ∃ e : Equiv.Perm ℕ, e 0 = i ∧ e 1 = j := by
  have hs0 : Equiv.swap (0 : ℕ) i 0 = i := Equiv.swap_apply_left 0 i
  have hs1 : Equiv.swap (0 : ℕ) i 1 ≠ i := by
    intro h
    exact one_ne_zero ((Equiv.swap (0 : ℕ) i).injective (h.trans hs0.symm))
  refine ⟨(Equiv.swap (0 : ℕ) i).trans (Equiv.swap (Equiv.swap (0 : ℕ) i 1) j), ?_, ?_⟩
  · rw [Equiv.trans_apply, hs0, Equiv.swap_apply_of_ne_of_ne hs1.symm hij]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

private lemma dirac_pair_eq (Λ : Law Arr) (e : Equiv.Perm ℕ)
    (hΛ : Λ.map (fun R i j => R (e i) (e j)) = Λ) :
    Λ.toMeasure.map (fun R : Arr => R (e 0) (e 1)) =
      Λ.toMeasure.map (fun R : Arr => R 0 1) := by
  have hT : Λ.toMeasure.map (fun (R : Arr) (i j : ℕ) => R (e i) (e j)) = Λ.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure hΛ
  have hE : Measurable (fun R : Arr => R 0 1) := dirac_meas_coord 0 1
  calc Λ.toMeasure.map (fun R : Arr => R (e 0) (e 1))
      = (Λ.toMeasure.map (fun (R : Arr) (i j : ℕ) => R (e i) (e j))).map
          (fun R : Arr => R 0 1) := (Measure.map_map hE (dirac_meas_perm e)).symm
    _ = Λ.toMeasure.map (fun R : Arr => R 0 1) := by rw [hT]

public theorem DiracRelabel : Parisi.DiracRelabelStatement := by
  intro Λ hΛ i j hij
  obtain ⟨e, he0, he1⟩ := dirac_perm_pair i j hij
  have h := dirac_pair_eq Λ e (hΛ e)
  rw [he0, he1] at h
  exact ⟨dirac_meas_coord i j, h⟩

end Parisi.DiracTests.Proofs
