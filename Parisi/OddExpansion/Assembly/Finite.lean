module
public import Parisi.OddExpansion.Statements.Finite

public section
namespace Parisi
open Spatial MeasureTheory

theorem oeLaw_of_cylinders (hc : oeCylinderStatement) (hw : oeWeightIntegralStatement)
    (ho : oeOuterStatement) : oeLawStatement := by
  intro p d L ha i B n
  let G := (auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus B
  have hG : Measurable G := (ha.2.2.2.2.2.1 _ _ B).1
  have hq := hw d L n G hG
  refine ⟨fun u => ∫ ω, oeWeight (G ω) u ∂ambient d L,
    fun u => integral_nonneg (hq u).1, ?_⟩
  intro f hf
  have hf' := hc d L n f hf
  exact (ho d L n G f hf'.1 (fun ω => (hf'.2 (G ω)).1) (fun u => (hq u).2) (fun ω => ((hc d L n f hf).2 (G ω)).2)).2.2

theorem oeApplyFirst_of_matrix (hform : oeFormFirstStatement)
    (hmat : oeMatrixFirstStatement) : oeApplyFirstStatement := by
  intro d L J r n R hJ Z hZ x σ τ h
  have hm := hmat d L J n (fun G hg => hform d L G n R (hJ G hg).1.1) σ τ h
  have hz : Z σ = Z τ := funext (fun y => hZ y σ τ h)
  change act (matrix J σ) (Z σ) x = act (matrix J τ) (Z τ) x
  rw [hm, hz]

end Parisi
