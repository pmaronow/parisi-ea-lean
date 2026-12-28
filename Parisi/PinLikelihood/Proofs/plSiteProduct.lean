module
public import Parisi.PinLikelihood.Statements.Moments

open scoped Classical
namespace Parisi.PinLikelihood.Proofs

open Parisi.Spatial

private theorem plSite_pinned (g h : ℝ) (hg : 0 < g) :
    Parisi.plSite g 0 h 0 = 1 := by
  unfold Parisi.plSite
  simp only [add_zero]
  rw [div_self hg.ne', Real.sqrt_one, sub_self, Real.exp_zero, one_mul]

private theorem likelihood_factor_eq (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (B : Finset (Parisi.Torus d L)) (z : Parisi.Noise (Parisi.Torus d L))
    (hshift : Parisi.plShiftEvalStatement) (y : Parisi.Torus d L) (hy : y ∉ B) :
    (let v := tiltVar p B y
     let h := Real.sqrt p.γ * z (.inl y)
     Real.sqrt (p.γ / (p.γ + v)) *
       Real.exp (h ^ 2 / (2 * p.γ) - (h + tiltField p B y z) ^ 2 / (2 * (p.γ + v))))
      = Parisi.plSite p.γ (Parisi.plV p B y) (z (.inl y)) (Parisi.plShift p B y z) := by
  have h1 : Parisi.plV p B y = tiltVar p B y := by
    simp [Parisi.plV, hy]
  have h2 : Parisi.plShift p B y z = tiltField p B y z := by
    rw [hshift p d L B y z]
    simp [hy]
  rw [h1, h2]
  unfold Parisi.plSite
  rfl

public theorem plSiteProduct : Parisi.plSiteProductStatement := by
  intro hshift p d L B z
  have hsplit : likelihood p B z =
      ∏ y ∈ Bᶜ, Parisi.plSite p.γ (Parisi.plV p B y) (z (.inl y)) (Parisi.plShift p B y z) := by
    unfold likelihood
    apply Finset.prod_congr rfl
    intro y hy
    exact likelihood_factor_eq p d L B z hshift y (Finset.mem_compl.mp hy)
  rw [hsplit]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro y _ hy
  have hy' : y ∈ B := by simpa [Finset.mem_compl] using hy
  have h1 : Parisi.plV p B y = 0 := by
    simp [Parisi.plV, hy']
  have h2 : Parisi.plShift p B y z = 0 := by
    rw [hshift p d L B y z]
    simp [hy']
  rw [h1, h2]
  exact plSite_pinned p.γ (z (.inl y)) p.hγ

end Parisi.PinLikelihood.Proofs
