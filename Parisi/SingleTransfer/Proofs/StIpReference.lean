module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory

variable {d : Parisi.Dim} {L : Parisi.Side}

private lemma twist_const_smul (c : ℝ) (y : Parisi.Torus d L → ℝ)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.Spatial.twist (fun _ => c) y σ = c * Parisi.Spatial.twist (fun _ => 1) y σ := by
  unfold Parisi.Spatial.twist
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  ring

private lemma leafScore_apply (e : Parisi.Spatial.Env d L) (α : Parisi.Spatial.Leaves d)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.ST.Ip.leafScore e (α, σ) =
      Parisi.Spatial.twist (fun _ => 1) (Parisi.Spatial.leafField e.2 α) σ := rfl

private lemma weight_split (p : Parisi.Parameters) (e : Parisi.Spatial.Env d L)
    (α : Parisi.Spatial.Leaves d) (σ : Parisi.Spin (Parisi.Torus d L)) (s : ℝ) :
    Parisi.ST.Ip.weight (Parisi.ST.Ip.baseEnergy p e) (Parisi.ST.Ip.leafScore e) s (α, σ) =
      Real.exp (Parisi.profileEnergy p (Parisi.torusK d L) e.1 σ) *
        Real.exp (Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.leafField e.2 α) σ) := by
  simp only [Parisi.ST.Ip.weight, Parisi.ST.Ip.baseEnergy, leafScore_apply,
    twist_const_smul s, Real.exp_add]

private lemma integrable_base (p : Parisi.Parameters) (e : Parisi.Spatial.Env d L) (s : ℝ)
    (h : ∀ σ : Parisi.Spin (Parisi.Torus d L), Integrable
      (fun α => Real.exp (Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.leafField e.2 α) σ))
      e.2.1.toMeasure) :
    Integrable (Parisi.ST.Ip.weight (Parisi.ST.Ip.baseEnergy p e) (Parisi.ST.Ip.leafScore e) s)
      (Parisi.ST.Ip.base e) := by
  have : NeZero L.1 := ⟨by have := L.2; omega⟩
  have hmeas : Measurable
      (Parisi.ST.Ip.weight (Parisi.ST.Ip.baseEnergy p e) (Parisi.ST.Ip.leafScore e) s) :=
    measurable_of_countable _
  unfold Parisi.ST.Ip.base
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2
    ⟨ae_of_all _ fun σ => ?_, Integrable.of_finite⟩
  have hfun : (fun α => Parisi.ST.Ip.weight (Parisi.ST.Ip.baseEnergy p e)
      (Parisi.ST.Ip.leafScore e) s (α, σ)) =
      fun α => Real.exp (Parisi.profileEnergy p (Parisi.torusK d L) e.1 σ) *
        Real.exp (Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.leafField e.2 α) σ) :=
    funext fun α => weight_split p e α σ s
  rw [hfun]
  exact (h σ).const_mul _

private lemma expEnds_of_integrable (p : Parisi.Parameters) (e : Parisi.Spatial.Env d L)
    (h2 : ∀ σ : Parisi.Spin (Parisi.Torus d L), Integrable
      (fun α => Real.exp (Parisi.Spatial.twist (fun _ => (2 : ℝ))
        (Parisi.Spatial.leafField e.2 α) σ)) e.2.1.toMeasure)
    (hm2 : ∀ σ : Parisi.Spin (Parisi.Torus d L), Integrable
      (fun α => Real.exp (Parisi.Spatial.twist (fun _ => (-2 : ℝ))
        (Parisi.Spatial.leafField e.2 α) σ)) e.2.1.toMeasure) :
    Parisi.ST.Ip.expEnds (Parisi.ST.Ip.base e) (Parisi.ST.Ip.baseEnergy p e)
      (Parisi.ST.Ip.leafScore e) := by
  have : NeZero L.1 := ⟨by have := L.2; omega⟩
  unfold Parisi.ST.Ip.expEnds
  refine ⟨?_, measurable_of_countable _, measurable_of_countable _,
    integrable_base p e 2 h2, integrable_base p e (-2) hm2⟩
  intro hzero
  have h1 : Parisi.ST.Ip.base e Set.univ = 0 := by simp [hzero]
  unfold Parisi.ST.Ip.base at h1
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h1
  exact (Measure.measure_univ_ne_zero.2 Measure.count_ne_zero'') h1

public theorem StIpReference : Parisi.StIpReferenceStatement := by
  unfold Parisi.StIpReferenceStatement
  intro p d L haux
  obtain ⟨-, -, -, -, hint, -, -, -⟩ := haux
  have htree : IsProbabilityMeasure (Parisi.Spatial.treeLaw d L) := by
    unfold Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
    infer_instance
  have hτ : ∀ᵐ τ ∂Parisi.Spatial.treeLaw d L,
      (∀ σ : Parisi.Spin (Parisi.Torus d L), Integrable
        (fun α => Real.exp (Parisi.Spatial.twist (fun _ => (2 : ℝ))
          (Parisi.Spatial.leafField τ α) σ)) τ.1.toMeasure) ∧
      (∀ σ : Parisi.Spin (Parisi.Torus d L), Integrable
        (fun α => Real.exp (Parisi.Spatial.twist (fun _ => (-2 : ℝ))
          (Parisi.Spatial.leafField τ α) σ)) τ.1.toMeasure) :=
    ((hint (fun _ => (2 : ℝ))).and (hint (fun _ => (-2 : ℝ)))).mono
      fun τ h => ⟨fun σ => (h.1 σ).1, fun σ => (h.2 σ).1⟩
  have hQ : Measure.QuasiMeasurePreserving Prod.snd (Parisi.Spatial.ambient d L)
      (Parisi.Spatial.treeLaw d L) := Measure.quasiMeasurePreserving_snd
  have hae := hQ.ae hτ
  refine ⟨?_, ?_⟩
  · unfold Parisi.Spatial.ambient
    infer_instance
  · filter_upwards [hae] with e he
    exact expEnds_of_integrable p e he.1 he.2

end Parisi.SingleTransfer.Proofs
