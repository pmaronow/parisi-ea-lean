module
public import Parisi.AuxPath.Statements.IPKernel

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private theorem base_treeZ (d : Dim) (L : Side) (H : Spin (Torus d L) → ℝ) (s : ℝ)
    (τ : Spatial.Tree d L) (v : Spatial.Leaves d) :
    AuxPath.IP.base H s (AuxPath.IP.treeZ τ v) =
      ∑ σ, Real.exp (H σ) *
        Real.exp (Spatial.twist (d := d) (L := L) (fun _ => s) (Spatial.leafField τ v) σ) := by
  simp only [AuxPath.IP.base, AuxPath.IP.fieldEnergy, Parisi.partition, AuxPath.IP.treeZ,
    Spatial.leafField, Real.exp_add]

private theorem leaf_mass_facts (d : Dim) (L : Side) (H : Spin (Torus d L) → ℝ) (s : ℝ)
    (τ : Spatial.Tree d L)
    (hτ : ∀ σ : Spin (Torus d L),
      Integrable (fun α : Spatial.Leaves d =>
        Real.exp (Spatial.twist (d := d) (L := L) (fun _ => s) (Spatial.leafField τ α) σ))
        τ.1.toMeasure ∧
      0 < Spatial.extra (fun _ => s) τ σ) :
    Integrable (fun v => AuxPath.IP.base H s (AuxPath.IP.treeZ τ v)) (AuxPath.IP.treeK τ) ∧
      0 < ∫ v, AuxPath.IP.base H s (AuxPath.IP.treeZ τ v) ∂(AuxPath.IP.treeK τ) := by
  have hint : ∀ σ : Spin (Torus d L),
      Integrable (fun v : Spatial.Leaves d =>
        Real.exp (H σ) *
          Real.exp (Spatial.twist (d := d) (L := L) (fun _ => s) (Spatial.leafField τ v) σ))
        (AuxPath.IP.treeK τ) :=
    fun σ => (hτ σ).1.const_mul (Real.exp (H σ))
  have hint_sum : Integrable (fun v => AuxPath.IP.base H s (AuxPath.IP.treeZ τ v))
      (AuxPath.IP.treeK τ) := by
    simp only [base_treeZ]
    exact integrable_finsetSum Finset.univ (fun σ _ => hint σ)
  have heq : ∫ v, AuxPath.IP.base H s (AuxPath.IP.treeZ τ v) ∂(AuxPath.IP.treeK τ) =
      ∑ σ, Real.exp (H σ) * Spatial.extra (fun _ => s) τ σ := by
    simp only [base_treeZ]
    rw [integral_finsetSum Finset.univ (fun σ _ => hint σ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul]
    rfl
  have hpos : 0 < ∑ σ, Real.exp (H σ) * Spatial.extra (fun _ => s) τ σ :=
    Finset.sum_pos (fun σ _ => mul_pos (Real.exp_pos _) (hτ σ).2)
      ⟨fun _ => true, Finset.mem_univ _⟩
  refine ⟨hint_sum, ?_⟩
  rw [heq]
  exact hpos

public theorem auxPathIPBase : Parisi.auxPathIPBaseStatement := by
  unfold Parisi.auxPathIPBaseStatement
  intro hAux d L H s
  have hfacts : Parisi.Spatial.auxFacts ⟨1, 1, one_pos, one_pos⟩ d L :=
    hAux ⟨1, 1, one_pos, one_pos⟩ d L

  have hfifth := hfacts.2.2.2.2.1
  unfold AuxPath.IP.regular
  filter_upwards [hfifth (fun _ => s)] with τ hτ
  exact leaf_mass_facts d L H s τ hτ

end Parisi.AuxPath.Proofs
