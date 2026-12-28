module
public import Parisi.Gauge.Statements.Curvature

namespace Parisi.Gauge.Proofs

private theorem gaugeReflect_add_smul_apply {I : Type} (a z w : I → ℝ) (r : ℝ) :
    Parisi.gaugeReflect a (z + r • w) = Parisi.gaugeReflect a z + r • Parisi.gaugeReflect a w := by
  funext j
  simp only [Parisi.gaugeReflect, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem monomialPartition_reindex {S I : Type} [Fintype S] [Fintype I] {n : ℕ}
    (e : Fin n ≃ I) (sites : I → Finset S) (v g : I → ℝ) :
    SpinGlass.monomialPartition (sites ∘ e) (v ∘ e) (g ∘ e) =
      SpinGlass.monomialPartition sites v g := by
  unfold SpinGlass.monomialPartition
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  congr 1
  unfold SpinGlass.monomialExponent
  exact Equiv.sum_comp e (fun i => Real.sqrt (v i) * g i * SpinGlass.spinMonomial sites i σ)

public theorem GaugeReindex : Parisi.GaugeReindexStatement := by
  unfold Parisi.GaugeReindexStatement
  intro V _ _ a hd n e z w
  funext r
  have hx : Parisi.gaugeReflect a z ∘ e + r • (Parisi.gaugeReflect a w ∘ e) =
      Parisi.gaugeReflect a (z + r • w) ∘ e := by
    rw [gaugeReflect_add_smul_apply]
    funext i
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdict : SpinGlass.monomialPartition (Parisi.gaugeSites V) (Parisi.gaugeSquares a)
      (Parisi.gaugeReflect a (z + r • w)) = Parisi.partition (Parisi.amplitudeEnergy a (z + r • w)) :=
    (hd (z + r • w)).2.1
  unfold Parisi.gaugeLine Parisi.gaugePortLog Parisi.gaugeLogPartition
  rw [hx, monomialPartition_reindex e (Parisi.gaugeSites V) (Parisi.gaugeSquares a)
    (Parisi.gaugeReflect a (z + r • w)), hdict]

end Parisi.Gauge.Proofs
