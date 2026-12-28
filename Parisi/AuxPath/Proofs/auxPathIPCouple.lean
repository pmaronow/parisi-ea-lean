module
public import Parisi.AuxPath.Statements.IPKernel

namespace Parisi.AuxPath.Proofs

open MeasureTheory
open Parisi Parisi.Spatial Parisi.AuxPath.IP

private lemma integral_comp_eq_of_map_eq {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace E] {μ : Measure X} {ν : Measure Y}
    {φ : X → E} {ψ : Y → E} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hmap : μ.map φ = ν.map ψ) {h : E → ℝ} (hh : Measurable h) :
    ∫ x, h (φ x) ∂μ = ∫ y, h (ψ y) ∂ν := by
  have e1 : ∫ y, h y ∂(μ.map φ) = ∫ x, h (φ x) ∂μ :=
    integral_map hφ.aemeasurable hh.aestronglyMeasurable
  have e2 : ∫ y, h y ∂(ν.map ψ) = ∫ y, h (ψ y) ∂ν :=
    integral_map hψ.aemeasurable hh.aestronglyMeasurable
  rw [← e1, ← e2, hmap]

private lemma measurable_treeZ_uncurry (d : Dim) (L : Side) :
    Measurable (Function.uncurry (treeZ (d := d) (L := L))) := by
  refine measurable_from_prod_countable_left (fun y => ?_)
  have hy : Measurable fun τ : Tree d L => Cascade.pathMarks y τ.2 := by
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply (Cascade.child y i)).comp
      ((measurable_pi_apply i).comp measurable_snd)
  exact hy

private lemma measurable_treeK (d : Dim) (L : Side) :
    Measurable (treeK (d := d) (L := L)) :=
  measurable_subtype_coe.comp measurable_fst

private lemma treeK_isProb (d : Dim) (L : Side) (τ : Tree d L) :
    IsProbabilityMeasure (treeK τ) := by
  unfold treeK
  exact inferInstance

public theorem auxPathIPCouple : Parisi.auxPathIPCoupleStatement := by
  unfold Parisi.auxPathIPCoupleStatement
  intro hMeas d L Ω A _ _ P k z hmatch a b G ha hb hG u v
  unfold matched at hmatch
  obtain ⟨_hP, hk, hkm, hzm, Γ, _hΓ, R, f, g, hf, hg, hae⟩ := hmatch
  unfold Parisi.auxPathIPMeasStatement at hMeas

  have hIa : Measurable (fun p => ∫ x, a (z p x) ∂k p) :=
    hMeas d L Ω A k z hk hkm hzm a ha
  have hIb : Measurable (fun p => ∫ x, b (z p x) ∂k p) :=
    hMeas d L Ω A k z hk hkm hzm b hb
  have hv : Measurable v := hG.comp (hIa.prodMk hIb)

  have hIaT : Measurable (fun τ : Tree d L => ∫ x, a (treeZ τ x) ∂treeK τ) :=
    hMeas d L (Tree d L) (Leaves d) treeK treeZ (treeK_isProb d L)
      (measurable_treeK d L) (measurable_treeZ_uncurry d L) a ha
  have hIbT : Measurable (fun τ : Tree d L => ∫ x, b (treeZ τ x) ∂treeK τ) :=
    hMeas d L (Tree d L) (Leaves d) treeK treeZ (treeK_isProb d L)
      (measurable_treeK d L) (measurable_treeZ_uncurry d L) b hb
  have hu : Measurable u := hG.comp (hIaT.prodMk hIbT)
  have hzc : ∀ c : Ω, Measurable (z c) := by
    intro c
    have h1 : Measurable (fun x => Function.uncurry z (c, x)) :=
      hzm.comp (measurable_prodMk_left (x := c))
    exact h1

  have hpt : ∀ᵐ w ∂R, u (f w) = v (g w) := by
    filter_upwards [hae] with w hw
    have ea := integral_comp_eq_of_map_eq (measurable_of_countable (treeZ (f w)))
      (hzc (g w)) hw ha
    have eb := integral_comp_eq_of_map_eq (measurable_of_countable (treeZ (f w)))
      (hzc (g w)) hw hb
    show G (∫ x, a (treeZ (f w) x) ∂treeK (f w)) (∫ x, b (treeZ (f w) x) ∂treeK (f w)) =
      G (∫ x, a (z (g w) x) ∂k (g w)) (∫ x, b (z (g w) x) ∂k (g w))
    rw [ea, eb]
  have hae_int : (fun x => v (g x)) =ᵐ[R] (fun x => u (f x)) := by
    filter_upwards [hpt] with w hw
    exact hw.symm

  have hgv : Integrable v P ↔ Integrable (fun x => v (g x)) R :=
    (hg.integrable_comp hv.aestronglyMeasurable).symm
  have hfu : Integrable u (treeLaw d L) ↔ Integrable (fun x => u (f x)) R :=
    (hf.integrable_comp hu.aestronglyMeasurable).symm
  have hiff : Integrable (fun x => v (g x)) R ↔ Integrable (fun x => u (f x)) R :=
    ⟨fun h => h.congr hae_int, fun h => h.congr hae_int.symm⟩

  have hmean_v : ∫ p, v p ∂P = ∫ x, v (g x) ∂R := by
    conv_lhs => rw [← hg.map_eq]
    exact integral_map hg.measurable.aemeasurable hv.aestronglyMeasurable
  have hmean_u : ∫ τ, u τ ∂treeLaw d L = ∫ x, u (f x) ∂R := by
    conv_lhs => rw [← hf.map_eq]
    exact integral_map hf.measurable.aemeasurable hu.aestronglyMeasurable
  refine ⟨hgv.trans (hiff.trans hfu.symm), ?_⟩
  rw [hmean_v, hmean_u]
  exact integral_congr_ae hae_int

end Parisi.AuxPath.Proofs
