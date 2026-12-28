module
public import Parisi.WeakLaws.Statements.Topology
public import Mathlib.Topology.Order.ProjIcc

namespace Parisi.WeakLaws.Proofs

open MeasureTheory

private lemma continuous_embed_wl : Continuous Parisi.embed :=
  continuous_subtype_val.subtype_mk _

private lemma continuous_clamp_wl : Continuous Parisi.wlClamp :=
  continuous_projIcc.comp continuous_subtype_val

private lemma clamp_embed_apply_wl (q : Parisi.UnitQ) :
    Parisi.wlClamp (Parisi.embed q) = q :=
  Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem _ q.property))

private lemma clamp_comp_embed_wl : Parisi.wlClamp ∘ Parisi.embed = id := by
  funext q
  exact clamp_embed_apply_wl q

public theorem wlRetract : Parisi.wlRetractStatement := by
  have hE : Measurable Parisi.embed := continuous_embed_wl.measurable
  have hC : Measurable Parisi.wlClamp := continuous_clamp_wl.measurable
  refine ⟨continuous_embed_wl, hE, continuous_clamp_wl, hC, ?_⟩
  intro ν
  apply ProbabilityMeasure.toMeasure_injective
  show ((ν.map Parisi.embed).map Parisi.wlClamp).toMeasure = ν.toMeasure
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hC hE, clamp_comp_embed_wl, Measure.map_id]

end Parisi.WeakLaws.Proofs
