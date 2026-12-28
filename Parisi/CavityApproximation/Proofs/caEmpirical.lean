module
public import Parisi.CavityApproximation.Statements.Moments

namespace Parisi.CavityApproximation.Proofs

open Parisi

public theorem caEmpirical : Parisi.caEmpiricalStatement := by
  unfold Parisi.caEmpiricalStatement
  intro hRec hJen hAvg m μ h K hC n hn r
  have hR : ∀ (n : ℕ), 0 < n → ∀ x : CaVec n, (∀ i, 0 < x i) →
      0 < caAvg x ∧ (caAvg x)⁻¹ ≤ caAvg (fun i => (x i)⁻¹) := hRec
  have hJ : ∀ (n : ℕ), 0 < n → ∀ x : CaVec n, (∀ i, 0 < x i) →
      0 < caAvg x ∧ caAvg x ^ 2 ≤ caAvg (fun i => x i ^ 2) ∧
        ((caAvg x)⁻¹)^2 ≤ caAvg (fun i => ((x i)⁻¹)^2) := hJen hRec
  have hA : ∀ (X : Type) [MeasurableSpace X] (ν : MeasureTheory.Measure X) (L : ℝ)
      (k : ℕ), 0 < k → ∀ (f : Fin k → X → ℝ) (g : X → ℝ), Measurable g →
      (∀ i, caSq ν (f i) L) → (∀ y, g y ^ 2 ≤ caAvg (fun i => f i y ^ 2)) →
      caSq ν g L := hAvg
  have hCo : ∀ j : Fin m, caBoth μ (fun y => caU h (y j)) K := hC

  have hf_pos : ∀ (i : Fin n) (y : CaVec m), 0 < caU h (y (r i)) :=
    fun i y => (hCo (r i)).2.1 y
  have hf_meas : ∀ i : Fin n, Measurable (fun y : CaVec m => caU h (y (r i))) :=
    fun i => (hCo (r i)).1
  have hf_sq : ∀ i : Fin n, caSq μ (fun y : CaVec m => caU h (y (r i))) K :=
    fun i => (hCo (r i)).2.2.1
  have hf_inv_sq : ∀ i : Fin n,
      caSq μ (fun y : CaVec m => (caU h (y (r i)))⁻¹) K :=
    fun i => (hCo (r i)).2.2.2

  have hg_eq : ∀ y : CaVec m, caM h (caPick r y) =
      caAvg (fun i => caU h (y (r i))) := fun y => rfl
  have hgm : Measurable (fun y : CaVec m => caM h (caPick r y)) := by
    unfold caM caAvg caPick
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun i _ => hf_meas i)
  have hgm_inv : Measurable (fun y : CaVec m => (caM h (caPick r y))⁻¹) :=
    hgm.inv
  have hg_pos : ∀ y : CaVec m, 0 < caM h (caPick r y) := by
    intro y
    rw [hg_eq y]
    exact (hR n hn (fun i => caU h (y (r i))) (fun i => hf_pos i y)).1

  have hJ1 : ∀ y : CaVec m, (caM h (caPick r y)) ^ 2 ≤
      caAvg (fun i => (caU h (y (r i))) ^ 2) := by
    intro y
    rw [hg_eq y]
    exact (hJ n hn (fun i => caU h (y (r i))) (fun i => hf_pos i y)).2.1
  have hJ2 : ∀ y : CaVec m, (caM h (caPick r y))⁻¹ ^ 2 ≤
      caAvg (fun i => ((caU h (y (r i)))⁻¹) ^ 2) := by
    intro y
    rw [hg_eq y]
    exact (hJ n hn (fun i => caU h (y (r i))) (fun i => hf_pos i y)).2.2
  have hg_sq : caSq μ (fun y : CaVec m => caM h (caPick r y)) K :=
    hA (CaVec m) μ K n hn (fun i y => caU h (y (r i)))
      (fun y => caM h (caPick r y)) hgm hf_sq hJ1
  have hg_inv_sq : caSq μ (fun y : CaVec m => (caM h (caPick r y))⁻¹) K :=
    hA (CaVec m) μ K n hn (fun i y => (caU h (y (r i)))⁻¹)
      (fun y => (caM h (caPick r y))⁻¹) hgm_inv hf_inv_sq hJ2
  exact And.intro hgm (And.intro hg_pos (And.intro hg_sq hg_inv_sq))

end Parisi.CavityApproximation.Proofs
