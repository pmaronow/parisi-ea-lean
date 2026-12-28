module
public import Parisi.AuxKernel.Statements.Transport

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory
open Parisi.Spatial Parisi.Contracts Parisi.Cascade

private theorem amp_original_empty (d : Dim) (L : Side) :
    amp d L .original ∅ = (0 : Vec d L) := by
  funext x
  simp [amp]

private theorem extra_zero (d : Dim) (L : Side) (τ : Tree d L) (σ : Spin (Torus d L)) :
    extra (0 : Vec d L) τ σ = 1 := by
  simp [extra, twist]

private theorem hamiltonian_empty (p : Parameters) (d : Dim) (L : Side)
    (ω : Env d L) (σ : Spin (Torus d L)) :
    (auxSpin p (torusK d L) (amp d L .original ∅)).hamiltonian ω σ =
      profileEnergy p (torusK d L) ω.1 σ := by
  show profileEnergy p (torusK d L) ω.1 σ +
      Real.log (extra (amp d L .original ∅) ω.2 σ) = profileEnergy p (torusK d L) ω.1 σ
  rw [amp_original_empty, extra_zero, Real.log_one, add_zero]

private theorem pinned_of_ne {V : Type} (G : Law (Spin V)) (B : Finset V)
    (h : ¬ (G.toMeasure (pinEvent B) = 0)) :
    pinned G B = ⟨ProbabilityTheory.cond G.toMeasure (pinEvent B), cond_isProbabilityMeasure h⟩ :=
  dite_eq_right h

private theorem pinned_empty {V : Type} (G : Law (Spin V)) : pinned G ∅ = G := by
  have hu : pinEvent (∅ : Finset V) = Set.univ := by
    ext σ
    simp [pinEvent]
  have hne : ¬ (G.toMeasure (pinEvent (∅ : Finset V)) = 0) := by
    rw [hu, measure_univ]
    exact one_ne_zero
  have hc : ProbabilityTheory.cond G.toMeasure (pinEvent (∅ : Finset V)) = G.toMeasure := by
    rw [hu]
    exact cond_univ _
  rw [pinned_of_ne G ∅ hne]
  exact Subtype.ext hc

private theorem conditionPlus_empty (p : Parameters) (d : Dim) (L : Side) :
    (auxSpin p (torusK d L) (amp d L .original ∅)).conditionPlus ∅ =
      fun ω : Env d L => (profileKernel p (torusK d L)).realized ω.1 := by
  funext ω
  have h : (auxSpin p (torusK d L) (amp d L .original ∅)).realized ω =
      (profileKernel p (torusK d L)).realized ω.1 := by
    unfold SpinKernel.realized
    congr 1
    funext σ
    exact hamiltonian_empty p d L ω σ
  unfold SpinKernel.conditionPlus
  rw [h]
  exact pinned_empty _

private theorem treeLaw_isProb (d : Dim) (L : Side) : IsProbabilityMeasure (treeLaw d L) := by
  unfold treeLaw markedLaw
  infer_instance

public theorem AKZeroLaw : Parisi.AKZeroLawStatement := by
  unfold Parisi.AKZeroLawStatement
  intro hS hT p d L
  have hmeas : Measurable (profileKernel p (torusK d L)).realized :=
    (hS.2.2.1 (Torus d L) p (torusK d L)).1
  have hens : profileEnsemble p (torusK d L) = finite p d L := (hT p d L).2.1
  have hfin : (finite p d L).toMeasure =
      Measure.map (profileKernel p (torusK d L)).realized
        (iid (Features (Torus d L))).toMeasure := by
    rw [← hens]
    rfl
  have hprob : IsProbabilityMeasure (treeLaw d L) := treeLaw_isProb d L
  have hsw : Measure.map (fun ω : Env d L => (profileKernel p (torusK d L)).realized ω.1)
      (ambient d L) =
      Measure.map (profileKernel p (torusK d L)).realized
        (iid (Features (Torus d L))).toMeasure := by
    show Measure.map ((profileKernel p (torusK d L)).realized ∘ Prod.fst) (ambient d L) = _
    unfold ambient
    rw [← Measure.map_map hmeas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [conditionPlus_empty p d L]
  refine ⟨hmeas.comp measurable_fst, ?_⟩
  rw [hsw, hfin]

end Parisi.AuxKernel.Proofs
