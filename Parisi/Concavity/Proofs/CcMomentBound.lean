module
public import Parisi.Concavity.Statements.Model
public import Parisi.Vendor.Spin.SpinGlassOrder.PhysicalCalculus

namespace Parisi.Concavity.Proofs

open MeasureTheory Parisi.Local

private theorem cc_continuous_monomialGibbsWeight {S I : Type} [Fintype S] [Fintype I]
    (sites : I → Finset S) (v : I → ℝ) (σ : SpinGlass.Config S) :
    Continuous (fun g : I → ℝ => SpinGlass.monomialGibbsWeight sites v g σ) := by
  unfold SpinGlass.monomialGibbsWeight
  refine Continuous.div ?_ ?_ (fun g => (SpinGlass.monomialPartition_pos sites v g).ne')
  · unfold SpinGlass.monomialExponent
    fun_prop
  · unfold SpinGlass.monomialPartition SpinGlass.monomialExponent
    fun_prop

private theorem cc_continuous_meanSpinMonomial {S I : Type} [Fintype S] [Fintype I]
    (sites : I → Finset S) (v : I → ℝ) (i : I) :
    Continuous (fun g : I → ℝ => SpinGlass.meanSpinMonomial sites v g i) := by
  unfold SpinGlass.meanSpinMonomial
  exact continuous_finsetSum _ fun σ _ =>
    (cc_continuous_monomialGibbsWeight sites v σ).mul continuous_const

private theorem cc_continuous_sq (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ)
    (s : Edge V → ℝ) (e : Edge V) :
    Continuous (fun z : Noise V =>
      (SpinGlass.meanSpinMonomial (ccSites V) (Sum.elim h s) z (Sum.inr e)) ^ 2) :=
  (cc_continuous_meanSpinMonomial (ccSites V) (Sum.elim h s) (Sum.inr e)).pow 2

private theorem cc_norm_sq_le_one (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ)
    (s : Edge V → ℝ) (e : Edge V) (z : Noise V) :
    ‖(SpinGlass.meanSpinMonomial (ccSites V) (Sum.elim h s) z (Sum.inr e)) ^ 2‖ ≤ 1 := by
  have hb := SpinGlass.abs_meanSpinMonomial_le_one (ccSites V) (Sum.elim h s) z (Sum.inr e)
  rw [Real.norm_eq_abs, abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (one_pow 2)

public theorem CcMomentBound : Parisi.CcMomentBoundStatement := by
  unfold Parisi.CcMomentBoundStatement
  intro hsq V _ _ h s e
  dsimp only
  have key : ∀ z : Noise V,
      (∑ σ, spinWeight (varianceAmplitude h s) z σ * edgeSign σ e) ^ 2 =
        (SpinGlass.meanSpinMonomial (ccSites V) (Sum.elim h s) z (Sum.inr e)) ^ 2 :=
    fun z => hsq V h s e z
  simp only [key]
  exact ⟨cc_continuous_sq V h s e,
    fun z => cc_norm_sq_le_one V h s e z,
    Integrable.of_bound (cc_continuous_sq V h s e).aestronglyMeasurable 1
      (ae_of_all _ fun z => cc_norm_sq_le_one V h s e z)⟩

end Parisi.Concavity.Proofs
