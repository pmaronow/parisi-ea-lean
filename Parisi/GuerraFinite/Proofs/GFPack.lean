module
public import Parisi.GuerraFinite.Statements.Images

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory ProbabilityTheory

private lemma iid_toMeasure_eq_pi (I : Type) [Fintype I] :
    (Parisi.iid I).toMeasure = Measure.pi (fun _ : I => gaussianReal 0 1) := by
  show (Measure.infinitePi fun _ : I => gaussianReal 0 1) = _
  exact Measure.infinitePi_eq_pi (fun _ : I => gaussianReal 0 1)

private lemma measurable_pack_pair (I J : Type) :
    Measurable (fun p : (I → ℝ) × (J → ℝ) => Parisi.gfPack p.1 p.2) := by
  apply Measurable.of_eval
  intro s
  rcases s with i | j
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

private lemma measurable_pack_comp {Ω T I J : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    {u : Ω → I → ℝ} {v : T → J → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω : Ω × T => Parisi.gfPack (u ω.1) (v ω.2)) := by
  apply Measurable.of_eval
  intro s
  rcases s with i | j
  · exact (measurable_pi_apply i).comp (hu.comp measurable_fst)
  · exact (measurable_pi_apply j).comp (hv.comp measurable_snd)

private lemma pack_eq_symm (I J : Type) :
    (fun p : (I → ℝ) × (J → ℝ) => Parisi.gfPack p.1 p.2) =
      ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ J => ℝ)).symm := by
  funext p
  funext s
  rcases s with i | j <;> rfl

private lemma pack_map_pi (I J : Type) [Fintype I] [Fintype J] :
    ((Measure.pi (fun _ : I => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : J => gaussianReal 0 1))).map
      (fun p : (I → ℝ) × (J → ℝ) => Parisi.gfPack p.1 p.2) =
      Measure.pi (fun _ : I ⊕ J => gaussianReal 0 1) := by
  rw [pack_eq_symm I J]
  exact (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : I ⊕ J => ℝ)
    (fun _ => gaussianReal 0 1)).map_eq

public theorem GFPack : Parisi.GFPackStatement := by
  intro I J Ω T _ _ _ _ μ ρ _ _ u v hu hu_law hv hv_law
  refine ⟨measurable_pack_comp hu hv, ?_⟩
  have hmap : (μ.prod ρ).map (fun ω : Ω × T => Parisi.gfPack (u ω.1) (v ω.2)) =
      ((μ.prod ρ).map (Prod.map u v)).map
        (fun p : (I → ℝ) × (J → ℝ) => Parisi.gfPack p.1 p.2) := by
    exact (Measure.map_map (measurable_pack_pair I J) (hu.prodMap hv)).symm
  rw [hmap, ← Measure.map_prod_map μ ρ hu hv, hu_law, hv_law, iid_toMeasure_eq_pi I,
    iid_toMeasure_eq_pi J, pack_map_pi I J, iid_toMeasure_eq_pi (I ⊕ J)]

end Parisi.GuerraFinite.Proofs
