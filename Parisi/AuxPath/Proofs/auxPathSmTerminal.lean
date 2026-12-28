module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

section Helpers

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma auxExp_contDiff (ℓ : E →L[ℝ] ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun u => Real.exp (ℓ u)) :=
  Real.contDiff_exp.comp ℓ.contDiff

private lemma auxExp_norm_iter (ℓ : E →L[ℝ] ℝ) (n : ℕ) (w : E) :
    ‖iteratedFDeriv ℝ n (fun u => Real.exp (ℓ u)) w‖ ≤ ‖ℓ‖ ^ n * Real.exp (ℓ w) := by
  have h1 : iteratedFDeriv ℝ n (Real.exp ∘ ℓ) w =
      (iteratedFDeriv ℝ n Real.exp (ℓ w)).compContinuousLinearMap (fun _ : Fin n => ℓ) :=
    ContinuousLinearMap.iteratedFDeriv_comp_right ℓ
      (Real.contDiff_exp (n := (n : WithTop ℕ∞))) w (i := n) le_rfl
  have h2 : ‖(iteratedFDeriv ℝ n Real.exp (ℓ w)).compContinuousLinearMap (fun _ : Fin n => ℓ)‖ ≤
      ‖iteratedFDeriv ℝ n Real.exp (ℓ w)‖ * ∏ _i : Fin n, ‖ℓ‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have h3 : ‖iteratedFDeriv ℝ n Real.exp (ℓ w)‖ = Real.exp (ℓ w) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖iteratedFDeriv ℝ n (fun u => Real.exp (ℓ u)) w‖
      = ‖iteratedFDeriv ℝ n (Real.exp ∘ ℓ) w‖ := rfl
    _ = ‖(iteratedFDeriv ℝ n Real.exp (ℓ w)).compContinuousLinearMap (fun _ : Fin n => ℓ)‖ := by
        rw [h1]
    _ ≤ ‖iteratedFDeriv ℝ n Real.exp (ℓ w)‖ * ∏ _i : Fin n, ‖ℓ‖ := h2
    _ = ‖ℓ‖ ^ n * Real.exp (ℓ w) := by
        rw [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

private lemma auxExpSum_norm_iter {ι : Type} [Fintype ι] (ℓ : ι → E →L[ℝ] ℝ) (n : ℕ) (w : E) :
    ‖iteratedFDeriv ℝ n (fun u => ∑ σ, Real.exp (ℓ σ u)) w‖ ≤
      (∑ σ, ‖ℓ σ‖ ^ n) * ∑ σ, Real.exp (ℓ σ w) := by
  have hdiff : ∀ σ ∈ (Finset.univ : Finset ι),
      ContDiffAt ℝ (n : WithTop ℕ∞) (fun u => Real.exp (ℓ σ u)) w :=
    fun σ _ => (auxExp_contDiff (ℓ σ) _).contDiffAt
  have hsum : iteratedFDeriv ℝ n (fun u => ∑ σ, Real.exp (ℓ σ u)) w =
      ∑ σ, iteratedFDeriv ℝ n (fun u => Real.exp (ℓ σ u)) w :=
    iteratedFDeriv_fun_sum_apply hdiff
  have hterm : ∀ σ, ‖iteratedFDeriv ℝ n (fun u => Real.exp (ℓ σ u)) w‖ ≤
      ‖ℓ σ‖ ^ n * ∑ τ, Real.exp (ℓ τ w) := by
    intro σ
    have hsingle : Real.exp (ℓ σ w) ≤ ∑ τ, Real.exp (ℓ τ w) :=
      Finset.single_le_sum (f := fun τ => Real.exp (ℓ τ w))
        (fun τ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)
    exact (auxExp_norm_iter (ℓ σ) n w).trans
      (mul_le_mul_of_nonneg_left hsingle (pow_nonneg (norm_nonneg _) n))
  calc ‖iteratedFDeriv ℝ n (fun u => ∑ σ, Real.exp (ℓ σ u)) w‖
      = ‖∑ σ, iteratedFDeriv ℝ n (fun u => Real.exp (ℓ σ u)) w‖ := by rw [hsum]
    _ ≤ ∑ σ, ‖iteratedFDeriv ℝ n (fun u => Real.exp (ℓ σ u)) w‖ := norm_sum_le _ _
    _ ≤ ∑ σ, ‖ℓ σ‖ ^ n * ∑ τ, Real.exp (ℓ τ w) := Finset.sum_le_sum fun σ _ => hterm σ
    _ = (∑ σ, ‖ℓ σ‖ ^ n) * ∑ τ, Real.exp (ℓ τ w) := (Finset.sum_mul _ _ _).symm

end Helpers

section Terminal

private def auxTermLin (d : Dim) (L : Side) (σ : Spin (Torus d L)) :
    AuxPathSmSpace d L →ₗ[ℝ] ℝ where
  toFun w := w.1 σ + Spatial.twist (fun _ => 1) w.2 σ
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Spatial.twist, mul_add, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Spatial.twist, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

private noncomputable def auxTermCLM (d : Dim) (L : Side) (σ : Spin (Torus d L)) :
    AuxPathSmSpace d L →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (auxTermLin d L σ)

private lemma auxPartition_eq (d : Dim) (L : Side) :
    auxPathSmPartition (d := d) (L := L) = fun w => ∑ σ, Real.exp (auxTermCLM d L σ w) := by
  funext w
  rfl

end Terminal

public theorem auxPathSmTerminal : Parisi.auxPathSmTerminalStatement := by
  unfold Parisi.auxPathSmTerminalStatement
  intro d L
  rw [auxPartition_eq d L]
  unfold auxPathSmRelative
  refine ⟨?_, ?_, ?_⟩
  · exact ContDiff.sum fun σ _ => auxExp_contDiff (auxTermCLM d L σ) _
  · intro w
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩
  · intro n
    exact ⟨∑ σ, ‖auxTermCLM d L σ‖ ^ n, Finset.sum_nonneg fun σ _ => pow_nonneg (norm_nonneg _) n,
      fun w => auxExpSum_norm_iter (auxTermCLM d L) n w⟩

end Parisi.AuxPath.Proofs
