module
public import Parisi.Regression.Statements.Tests

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi.Regression.Proofs
open Parisi Parisi.Local Parisi.Contracts

private theorem clip_val_of_abs_le {C : Radius} {x : ℝ} (h : |x| ≤ C.val) :
    (clip C x).val = x := by
  have hx : x ∈ Set.Icc (-C.val) C.val := abs_le.mp h
  unfold clip
  rw [Set.projIcc_of_mem _ hx]

private theorem continuous_boxRead {C : Radius} :
    Continuous (fun R : Overlaps C.val => regBoxRead (C := C) R) := by
  unfold regBoxRead
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact continuous_subtype_val.comp ((continuous_apply b).comp (continuous_apply a))

private theorem exists_bound_overlaps {C : Radius} (g : Overlaps C.val → ℝ)
    (hg : Continuous g) : ∃ M : ℝ, ∀ R, |g R| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨M, fun R => by simpa [Real.norm_eq_abs] using hM R (Set.mem_univ R)⟩

private theorem bound_regR {C : Radius} (s : RegSite C) (f : (ℕ → ℕ → ℝ) → ℝ)
    (hf : Continuous f) (hbd : ∀ τ a b, |regR s τ a b| ≤ C.val) :
    ∃ M : ℝ, ∀ τ : RegSample s.U, |f (regR s τ)| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_overlaps (C := C)
    (fun R => f (regBoxRead (C := C) R)) (hf.comp continuous_boxRead)
  refine ⟨M, fun τ => ?_⟩
  have hbox : regBoxRead (C := C) (fun a b => clip C (regR s τ a b)) = regR s τ := by
    funext a b
    exact clip_val_of_abs_le (hbd τ a b)
  have h : |f (regBoxRead (C := C) (fun a b => clip C (regR s τ a b)))| ≤ M := hM _
  rw [hbox] at h
  exact h

private theorem measurable_weighted_entry {V : Type} [Fintype V] (w : V → ℝ) (a b : ℕ) :
    Measurable (fun τ : ℕ → Spin V => weighted w τ a b) := by
  unfold Parisi.weighted Parisi.u
  exact Finset.measurable_sum _ fun x _ => by fun_prop

private theorem measurable_regR {C : Radius} (s : RegSite C) :
    Measurable (fun τ : RegSample s.U => regR s τ) := by
  have h : ∀ a b, Measurable (fun τ : RegSample s.U => regR s τ a b) :=
    fun a b => measurable_weighted_entry (regK s) a b
  exact Measurable.of_eval fun a => Measurable.of_eval fun b => h a b

private theorem measurable_replica_integral {X : Type} [MeasurableSpace X]
    (hR : Measurable (replicas (X := X))) (h : (ℕ → X) → ℝ) (hh : Measurable h) :
    Measurable (fun G : Law X => ∫ τ, h τ ∂(replicas G).toMeasure) := by
  let κ : Kernel (Law X) (ℕ → X) :=
    ⟨fun G => (replicas G).toMeasure, measurable_subtype_coe.comp hR⟩
  exact (StronglyMeasurable.integral_kernel (κ := κ) hh.stronglyMeasurable).measurable

public theorem RegRealLaw : Parisi.RegRealLawStatement := by
  unfold Parisi.RegRealLawStatement
  intro hP hR p C s hrange hG f hf
  unfold Parisi.Contracts.ProfileStatement at hP
  unfold Parisi.Contracts.ReplicasStatement at hR
  unfold regRange at hrange
  have hbd : ∀ τ a b, |regR s τ a b| ≤ C.val := hrange.2
  have hfb : Continuous (fun R : Overlaps C.val => f (regBoxRead (C := C) R)) :=
    hf.comp continuous_boxRead
  have hfm : Measurable (fun τ : RegSample s.U => f (regR s τ)) :=
    hf.measurable.comp (measurable_regR s)
  obtain ⟨M, hM⟩ := bound_regR s f hf hbd
  have hRep : Measurable (fun G : Law (Spin s.U) => replicas G) := (hR.1 (Spin s.U)).1
  unfold Parisi.regSampling at hG
  obtain ⟨hGm, -, -, -, -, hGint⟩ := hG

  have hPr := ((hP p s.D.V s.D.K C s.D.valid s.bound).1 s.i).2.2.2.2.1
  have hmin := (hPr (⟨fun R => f (regBoxRead (C := C) R), hfb⟩ :
    ContinuousMap (Overlaps C.val) ℝ)).2
  simp only [ContinuousMap.coe_mk] at hmin
  have hval : ∀ σ : RegSample s.U,
      regBoxRead (C := C) (fun j k => clip C
        (weighted (fun x : Outside s.i => s.D.K s.i x.val) σ j k)) = regR s σ := by
    intro σ
    funext a b
    exact clip_val_of_abs_le (hbd σ a b)
  simp only [hval] at hmin
  refine hmin.trans ?_

  have hΦ : Measurable (fun G : Law (Spin s.U) => ∫ σ, f (regR s σ) ∂(replicas G).toMeasure) :=
    measurable_replica_integral hRep (fun τ => f (regR s τ)) hfm
  have hpe : (Parisi.profileEnsemble p (Parisi.cavityProfile s.D.K s.i)).toMeasure =
      (iid (Features s.U)).toMeasure.map (regG (regPlain p s)) := rfl
  unfold Parisi.average
  rw [hpe, integral_map hGm.aemeasurable hΦ.aestronglyMeasurable]

  have hF : StronglyMeasurable (fun y : Noise s.U × RegSample s.U => f (regR s y.2)) :=
    (hfm.comp measurable_snd).stronglyMeasurable
  have hfiber : ∀ x, Integrable (fun τ : RegSample s.U => f (regR s τ))
      (replicas (regG (regPlain p s) x)).toMeasure := fun x =>
    Integrable.of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun τ => by
      simpa [Real.norm_eq_abs] using hM τ)
  have houter : Integrable (fun x => ∫ τ, ‖f (regR s τ)‖
      ∂(replicas (regG (regPlain p s) x)).toMeasure) (iid (Features s.U)).toMeasure := by
    have hmeas : Measurable (fun x => ∫ τ, ‖f (regR s τ)‖
        ∂(replicas (regG (regPlain p s) x)).toMeasure) :=
      (measurable_replica_integral hRep (fun τ => ‖f (regR s τ)‖) hfm.norm).comp hGm
    refine Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun x => ?_)
    have h1 := norm_integral_le_of_norm_le_const (μ := (replicas (regG (regPlain p s) x)).toMeasure)
      (f := fun τ => ‖f (regR s τ)‖) (C := M)
      (ae_of_all _ fun τ => by simpa [Real.norm_eq_abs] using hM τ)
    simpa using h1
  have hint := (hGint ℝ _ hF).1.mpr ⟨ae_of_all _ hfiber, houter⟩
  exact ((hGint ℝ _ hF).2 hint).symm

end Parisi.Regression.Proofs
