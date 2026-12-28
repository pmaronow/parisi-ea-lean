module
public import Parisi.PinProducts.Statements.Observables

namespace Parisi.PinProducts.Proofs

open MeasureTheory

variable {d : Dim} {L : Side}

theorem measurable_mass_aux (σ : Spin (Torus d L)) :
    Measurable (fun g : Law (Spin (Torus d L)) => Parisi.PP.mass g σ) := by
  have hs : MeasurableSet ({σ} : Set (Spin (Torus d L))) := measurableSet_singleton σ
  have h1 : Measurable (fun g : Law (Spin (Torus d L)) => g.toMeasure {σ}) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  exact h1.ennreal_toReal

theorem mass_nonneg_aux (g : Law (Spin (Torus d L))) (σ : Spin (Torus d L)) :
    0 ≤ Parisi.PP.mass g σ := by
  unfold Parisi.PP.mass
  exact measureReal_nonneg

theorem mass_le_one_aux (g : Law (Spin (Torus d L))) (σ : Spin (Torus d L)) :
    Parisi.PP.mass g σ ≤ 1 := by
  unfold Parisi.PP.mass
  exact measureReal_le_one

theorem prod_mass_le_one_aux (g : Law (Spin (Torus d L))) (j : ℕ)
    (σ : Fin j → Spin (Torus d L)) :
    ∏ l, Parisi.PP.mass g (σ l) ≤ 1 :=
  Finset.prod_le_one₀ (fun l _ => mass_nonneg_aux g (σ l))
    (fun l _ => mass_le_one_aux g (σ l))

theorem abs_tupleMass_le_aux (last : Finset (Torus d L)) (g : Law (Spin (Torus d L)))
    (h : |Parisi.PP.avg g last| ≤ 1) (j : ℕ) (σ : Fin j → Spin (Torus d L)) :
    |Parisi.PP.tupleMass last σ g| ≤ 1 := by
  unfold Parisi.PP.tupleMass
  rw [abs_mul, Finset.abs_prod]
  have hm : ∀ l, |Parisi.PP.mass g (σ l)| = Parisi.PP.mass g (σ l) :=
    fun l => abs_of_nonneg (mass_nonneg_aux g (σ l))
  simp only [hm]
  have hP := prod_mass_le_one_aux g j σ
  have hN : 0 ≤ ∏ l, Parisi.PP.mass g (σ l) :=
    Finset.prod_nonneg fun l _ => mass_nonneg_aux g (σ l)
  nlinarith [abs_nonneg (Parisi.PP.avg g last)]

theorem measurable_tupleMass_aux (last : Finset (Torus d L))
    (h : Measurable (fun g : Law (Spin (Torus d L)) => Parisi.PP.avg g last))
    (j : ℕ) (σ : Fin j → Spin (Torus d L)) :
    Measurable (Parisi.PP.tupleMass last σ) := by
  unfold Parisi.PP.tupleMass
  exact h.mul (Finset.measurable_prod Finset.univ fun l _ => measurable_mass_aux (σ l))

public theorem PPAtomBounds : Parisi.PPAtomBoundsStatement := by
  intro d L last hmeas hbound j σ
  exact ⟨measurable_tupleMass_aux last hmeas j σ,
    fun g => abs_tupleMass_le_aux last g (hbound g) j σ⟩

end Parisi.PinProducts.Proofs
