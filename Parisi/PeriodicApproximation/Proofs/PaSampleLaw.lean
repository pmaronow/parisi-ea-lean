module
public import Parisi.PeriodicApproximation.Statements.Cylinders
public import Parisi.Vendor.Spin.SpinGlassOrder.StateSampling

open MeasureTheory

namespace Parisi.PeriodicApproximation.Proofs

open Parisi

private def zeroDisorder (d : Dim) : SpinGlass.Disorder (SpinGlass.Lattice d.val) :=
  fun _ => 0

private noncomputable def jointOf (d : Dim) (Q : Ensemble (Lattice d)) :
    SpinGlass.JointLaw d.val :=
  Q.map (fun G => (zeroDisorder d, G))

private noncomputable def sampledLaw (d : Dim) (n : ℕ) (Q : Ensemble (Lattice d)) :
    ProbabilityMeasure (SpinGlass.DisorderState d.val ×
      (Fin n → SpinGlass.Config (SpinGlass.Lattice d.val))) :=
  ⟨SpinGlass.sampledReplicas (jointOf d Q) n,
    SpinGlass.sampledReplicas_isProbability (jointOf d Q) n⟩

private noncomputable def mixedLaw (d : Dim) (n : ℕ) (Q : Ensemble (Lattice d)) :
    Law (Fin n → Spin (Lattice d)) :=
  (sampledLaw d n Q).map Prod.snd

private theorem zero_pair_measurable (d : Dim) :
    Measurable (fun G : Law (Spin (Lattice d)) => (zeroDisorder d, G)) :=
  measurable_const.prodMk measurable_id

public theorem PaSampleLaw : Parisi.PaSampleLawStatement := by
  intro d n Q
  refine ⟨mixedLaw d n Q, ?_⟩
  intro F hm _hQ

  have hcs : HasCompactSupport (⇑F : (Fin n → Spin (Lattice d)) → ℝ) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  have hFint : Integrable (⇑F : (Fin n → Spin (Lattice d)) → ℝ)
      (mixedLaw d n Q).toMeasure :=
    F.continuous.integrable_of_hasCompactSupport hcs

  have hpull : Integrable (fun p : SpinGlass.DisorderState d.val ×
      (Fin n → SpinGlass.Config (SpinGlass.Lattice d.val)) => (⇑F) p.2)
      (SpinGlass.sampledReplicas (jointOf d Q) n) := by
    have h1 : Integrable (⇑F : (Fin n → Spin (Lattice d)) → ℝ)
        ((sampledLaw d n Q).toMeasure.map Prod.snd) := hFint
    exact h1.comp_measurable measurable_snd
  have hRE := SpinGlass.replicaExpectation_eq_integral (k := n) (jointOf d Q)
    (fun _ σ => (⇑F : (Fin n → Spin (Lattice d)) → ℝ) σ) hpull

  have hL : ∫ G, paPiEval F G ∂Q.toMeasure =
      ∫ z, paPiEval F z.2 ∂(jointOf d Q).toMeasure := by
    unfold jointOf
    rw [ProbabilityMeasure.toMeasure_map]
    exact (integral_map (zero_pair_measurable d).aemeasurable
      (hm.comp measurable_snd).aestronglyMeasurable).symm

  have hRE' : ∫ z, paPiEval F z.2 ∂(jointOf d Q).toMeasure =
      SpinGlass.replicaExpectation (jointOf d Q) (fun _ σ => (⇑F) σ) := rfl

  have hPush : ∫ p, (⇑F) p.2 ∂SpinGlass.sampledReplicas (jointOf d Q) n =
      ∫ σ, (⇑F : (Fin n → Spin (Lattice d)) → ℝ) σ ∂(mixedLaw d n Q).toMeasure := by
    have hmap : (mixedLaw d n Q).toMeasure =
        (SpinGlass.sampledReplicas (jointOf d Q) n).map Prod.snd := rfl
    rw [hmap, integral_map measurable_snd.aemeasurable F.continuous.aestronglyMeasurable]
  exact ⟨hFint, by
    calc ∫ G, paPiEval F G ∂Q.toMeasure
        = ∫ z, paPiEval F z.2 ∂(jointOf d Q).toMeasure := hL
      _ = SpinGlass.replicaExpectation (jointOf d Q) (fun _ σ => (⇑F) σ) := hRE'
      _ = ∫ p, (⇑F) p.2 ∂SpinGlass.sampledReplicas (jointOf d Q) n := hRE
      _ = ∫ σ, (⇑F : (Fin n → Spin (Lattice d)) → ℝ) σ ∂(mixedLaw d n Q).toMeasure := hPush⟩

end Parisi.PeriodicApproximation.Proofs
