module
public import Parisi.SingleTransfer.Statements.Rotation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory Parisi Parisi.ST Parisi.Local

private instance instIsProbMu (d : Dim) (L : Side) : IsProbabilityMeasure (μ d L) := by
  unfold μ
  infer_instance

private theorem kernel_facts {d : Dim} {L : Side} {P : Obs d L} (hP : roKernel P) :
    (∀ σ, Measurable fun w => P w σ) ∧ (∀ w σ, 0 ≤ P w σ) ∧ (∀ w, ∑ σ, P w σ = 1) := by
  have h : (∀ σ, Measurable fun w => P w σ) ∧ ∀ w, roProb (P w) := hP
  refine ⟨h.1, fun w σ => ?_, fun w => ?_⟩
  · have hw : (∀ τ, 0 < P w τ) ∧ ∑ τ, P w τ = 1 := h.2 w
    exact (hw.1 σ).le
  · have hw : (∀ τ, 0 < P w τ) ∧ ∑ τ, P w τ = 1 := h.2 w
    exact hw.2

private theorem weight_integrable {d : Dim} {L : Side} {P : Obs d L} (hP : roKernel P)
    (σ : X d L) : Integrable (fun w => P w σ) (μ d L) := by
  obtain ⟨hm, hpos, hsum⟩ := kernel_facts hP
  refine Integrable.of_bound (hm σ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => ?_)
  show ‖P w σ‖ ≤ 1
  rw [Real.norm_of_nonneg (hpos w σ)]
  calc P w σ ≤ ∑ τ, P w τ := Finset.single_le_sum (fun τ _ => hpos w τ) (Finset.mem_univ σ)
    _ = 1 := hsum w

private theorem weight_mass {d : Dim} {L : Side} {P : Obs d L} (hP : roKernel P) :
    ∑ σ, ∫ w, P w σ ∂μ d L = 1 := by
  obtain ⟨_, _, hsum⟩ := kernel_facts hP
  have h0 : ∫ w, ∑ σ, P w σ ∂μ d L = ∑ σ, ∫ w, P w σ ∂μ d L :=
    integral_finsetSum Finset.univ fun σ _ => weight_integrable hP σ
  have h1 : ∫ w, ∑ σ, P w σ ∂μ d L = ∫ _w, (1 : ℝ) ∂μ d L :=
    integral_congr_ae (Filter.Eventually.of_forall hsum)
  rw [← h0, h1]
  simp

private theorem roSecond_eq {d : Dim} {L : Side} (P : Obs d L) (a : X d L → W d L) :
    roSecond P a = fun x => ∑ σ, P x.1 σ * lin (a σ) x.2 ^ 2 :=
  funext fun _ => rfl

private theorem term_integrable {d : Dim} {L : Side} {P : Obs d L} {a : X d L → W d L}
    (hP : roKernel P) (hint : ∀ σ, Integrable (fun y => lin (a σ) y ^ 2) (μ d L))
    (σ : X d L) :
    Integrable (fun x : RoPair d L => P x.1 σ * lin (a σ) x.2 ^ 2) (roLaw d L) := by
  unfold roLaw
  exact Integrable.mul_prod (weight_integrable hP σ) (hint σ)

private theorem term_integral {d : Dim} {L : Side} (P : Obs d L) (a : X d L → W d L)
    (σ : X d L) :
    ∫ x : RoPair d L, P x.1 σ * lin (a σ) x.2 ^ 2 ∂roLaw d L =
      (∫ w, P w σ ∂μ d L) * ∫ y, lin (a σ) y ^ 2 ∂μ d L := by
  unfold roLaw
  exact integral_prod_mul (fun w => P w σ) (fun y => lin (a σ) y ^ 2)

private theorem sum_integrable {d : Dim} {L : Side} {P : Obs d L} {a : X d L → W d L}
    (hP : roKernel P) (hint : ∀ σ, Integrable (fun y => lin (a σ) y ^ 2) (μ d L)) :
    Integrable (fun x : RoPair d L => ∑ σ, P x.1 σ * lin (a σ) x.2 ^ 2) (roLaw d L) :=
  integrable_finsetSum Finset.univ fun σ _ => term_integrable hP hint σ

public theorem StRoMoment : Parisi.StRoMomentStatement := by
  intro d L P a K hP hint hK
  have hpos := (kernel_facts hP).2.1
  have hfun := roSecond_eq P a
  have hsec : Integrable (roSecond P a) (roLaw d L) := by
    rw [hfun]
    exact sum_integrable hP hint
  refine ⟨hsec, ?_⟩
  have e1 : ∫ x, ∑ σ, P x.1 σ * lin (a σ) x.2 ^ 2 ∂roLaw d L =
      ∑ σ, ∫ x, P x.1 σ * lin (a σ) x.2 ^ 2 ∂roLaw d L :=
    integral_finsetSum Finset.univ fun σ _ => term_integrable hP hint σ
  have hI_int : ∫ x, roSecond P a x ∂roLaw d L =
      ∑ σ, (∫ w, P w σ ∂μ d L) * ∫ y, lin (a σ) y ^ 2 ∂μ d L := by
    rw [hfun, e1]
    exact Finset.sum_congr rfl fun σ _ => term_integral P a σ
  have hA_nonneg : ∀ σ, 0 ≤ ∫ w, P w σ ∂μ d L := fun σ => integral_nonneg fun w => hpos w σ
  rw [hI_int]
  calc ∑ σ, (∫ w, P w σ ∂μ d L) * ∫ y, lin (a σ) y ^ 2 ∂μ d L
      ≤ ∑ σ, (∫ w, P w σ ∂μ d L) * K :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hK σ) (hA_nonneg σ)
    _ = (∑ σ, ∫ w, P w σ ∂μ d L) * K := by rw [Finset.sum_mul]
    _ = K := by rw [weight_mass hP, one_mul]

end Parisi.SingleTransfer.Proofs
