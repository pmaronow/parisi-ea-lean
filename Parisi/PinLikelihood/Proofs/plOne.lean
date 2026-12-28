module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

private theorem plMoment_one_eq_one (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Parisi.plMoment 1 r = 1 := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos
  have hnum : Real.rpow (1 - r ^ 2) ((1 : ℝ) / 2) = Real.sqrt (1 - r ^ 2) :=
    (Real.sqrt_eq_rpow _).symm
  have hden : Real.sqrt (1 - (1 : ℝ) ^ 2 * r ^ 2) = Real.sqrt (1 - r ^ 2) := by
    rw [one_pow, one_mul]
  unfold Parisi.plMoment
  rw [hnum, hden, div_self hs.ne']

private theorem tilt_nonneg_of_nonmem (hVar : Parisi.plVarianceNonnegStatement)
    (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) (y : Parisi.Torus d L) (hy : y ∉ B) :
    0 ≤ Parisi.Spatial.tiltVar p B y := by
  have := hVar p d L B y
  simp [Parisi.plV, hy] at this
  exact this

public theorem plOne : Parisi.plOneStatement := by
  intro hExact hVar hScales p d L B
  have hext : ∀ y ∉ B, (1 : ℝ) * Parisi.plExterior p B y < 1 := by
    intro y hy
    rw [one_mul]
    exact (hScales p.γ (Parisi.Spatial.tiltVar p B y) p.hγ
      (tilt_nonneg_of_nonmem hVar p d L B y hy)).2.2.1
  obtain ⟨hInt, hEq⟩ := hExact p d L B 1 zero_lt_one hext
  have hpow1 : ∀ x : ℝ, Real.rpow x 1 = x := fun x => Real.rpow_one x
  simp only [hpow1] at hInt hEq
  have hprod : (∏ y ∈ Bᶜ, Parisi.plMoment 1 (Parisi.plExterior p B y)) = 1 := by
    apply Finset.prod_eq_one
    intro y hy
    have hyB : y ∉ B := Finset.mem_compl.mp hy
    have hv := tilt_nonneg_of_nonmem hVar p d L B y hyB
    have hr0 : 0 ≤ Parisi.plExterior p B y :=
      (hScales p.γ (Parisi.Spatial.tiltVar p B y) p.hγ hv).2.1
    have hr1 : Parisi.plExterior p B y < 1 :=
      (hScales p.γ (Parisi.Spatial.tiltVar p B y) p.hγ hv).2.2.1
    exact plMoment_one_eq_one _ hr0 hr1
  refine ⟨hInt, ?_⟩
  rw [hEq, hprod]

end Parisi.PinLikelihood.Proofs
