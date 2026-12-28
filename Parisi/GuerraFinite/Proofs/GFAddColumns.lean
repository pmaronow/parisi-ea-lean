module
public import Parisi.GuerraFinite.Statements.Images

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private lemma lin_gfPack {I K : Type} [Fintype I] [Fintype K] (a z : I → ℝ) (b y : K → ℝ) :
    Parisi.Local.lin (Parisi.gfPack a b) (Parisi.gfPack z y) =
      Parisi.Local.lin a z + Parisi.Local.lin b y := by
  unfold Parisi.Local.lin Parisi.gfPack
  rw [Fintype.sum_sum_type]
  simp

private lemma pack_law_aux {J J2 Ω T : Type} [Fintype J] [Fintype J2]
    [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (ρ : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (u : Ω × T → J2 → ℝ) (hu : Measurable u)
    (hlaw : (μ.prod ρ).map u = (Parisi.iid J2).toMeasure)
    (hpack : Parisi.GFPackStatement) :
    Measurable (fun p : ((J → ℝ) × Ω) × T => Parisi.gfPack p.1.1 (u (p.1.2, p.2))) ∧
      (((Parisi.iid J).toMeasure.prod μ).prod ρ).map
          (fun p : ((J → ℝ) × Ω) × T => Parisi.gfPack p.1.1 (u (p.1.2, p.2)))
        = (Parisi.iid (J ⊕ J2)).toMeasure := by
  have hP := hpack J J2 (J → ℝ) (Ω × T) (Parisi.iid J).toMeasure (μ.prod ρ) id u
    measurable_id Measure.map_id hu hlaw
  have he := measurePreserving_prodAssoc (Parisi.iid J).toMeasure μ ρ
  have hF : Measurable (fun q : (J → ℝ) × (Ω × T) => Parisi.gfPack q.1 (u q.2)) := hP.1
  have hmeas : Measurable (fun p : ((J → ℝ) × Ω) × T => Parisi.gfPack p.1.1 (u (p.1.2, p.2))) :=
    hF.comp he.measurable
  refine ⟨hmeas, ?_⟩
  have hcomp :
      (((Parisi.iid J).toMeasure.prod μ).prod ρ).map
          (fun p : ((J → ℝ) × Ω) × T => Parisi.gfPack p.1.1 (u (p.1.2, p.2)))
        = (((Parisi.iid J).toMeasure.prod μ).prod ρ).map
          ((fun q : (J → ℝ) × (Ω × T) => Parisi.gfPack q.1 (u q.2)) ∘
            MeasurableEquiv.prodAssoc) := rfl
  rw [hcomp, ← Measure.map_map hF he.measurable, he.map_eq]
  exact hP.2

public theorem GFAddColumns : Parisi.GFAddColumnsStatement := by
  unfold Parisi.GFAddColumnsStatement
  intro hpack X J Ω T _ _ _ μ ρ _ _ a H C hH
  unfold Parisi.GFImage at hH ⊢
  intro I _ x
  obtain ⟨J2, hJ2, u, b, hu, hlaw, hHb, hCb⟩ := hH I x
  obtain ⟨hmeas, hlawNew⟩ := pack_law_aux (J := J) μ ρ u hu hlaw hpack
  refine ⟨J ⊕ J2, inferInstance,
    fun p => Parisi.gfPack p.1.1 (u (p.1.2, p.2)),
    fun i => Parisi.gfPack (a (x i)) (b i), hmeas, hlawNew, ?_, ?_⟩
  · intro p i
    beta_reduce
    rw [hHb (p.1.2, p.2) i, lin_gfPack]
  · intro i j
    beta_reduce
    rw [lin_gfPack, hCb i j]

end Parisi.GuerraFinite.Proofs
