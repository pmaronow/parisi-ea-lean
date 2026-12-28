module
public import Parisi.Sensitivity.Statements.Site
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

namespace Parisi.Sensitivity.Proofs
open Parisi MeasureTheory ProbabilityTheory Set

private lemma sensLog_at_sqrt {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (i : V) (z : Noise V) :
    sensLog p K i (Real.sqrt p.γ * z (Sum.inl i)) z =
      Real.log (partition (profileEnergy p K z)) := by
  have hs : Real.sqrt p.γ ≠ 0 := (Real.sqrt_pos.mpr p.hγ).ne'
  have hpin : sensPin p i (Real.sqrt p.γ * z (Sum.inl i)) z = z := by
    unfold sensPin
    rw [mul_div_cancel_left₀ _ hs, Function.update_eq_self]
  unfold sensLog
  rw [hpin]

private lemma sensLog_sub_le {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (i : V) (z : Noise V) (x y : ℝ)
    (hd : ∀ t : ℝ, HasDerivAt (fun s => sensLog p K i s z)
      (sensMag (amplitudes p K) (Sum.inl i) (sensPin p i t z)) t)
    (hb : ∀ t : ℝ, |sensMag (amplitudes p K) (Sum.inl i) (sensPin p i t z)| ≤ 1) :
    |sensLog p K i x z - sensLog p K i y z| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s => sensLog p K i s z) (s := (univ : Set ℝ)) (C := 1)
    (fun t _ => (hd t).differentiableAt)
    (fun t _ => by rw [(hd t).deriv, Real.norm_eq_abs]; exact hb t)
    convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma sensLog_measurable {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (i : V) (h : ℝ) :
    Measurable (fun z : Noise V => sensLog p K i h z) := by
  have hu : Continuous (fun z : Noise V => sensPin p i h z) := by
    unfold sensPin
    exact continuous_id.update _ continuous_const
  have hE : ∀ σ : Spin V,
      Continuous (fun z : Noise V => profileEnergy p K (sensPin p i h z) σ) := by
    intro σ
    unfold profileEnergy amplitudeEnergy
    refine continuous_finsetSum _ (fun e _ => ?_)
    exact ((continuous_const.mul ((continuous_apply e).comp hu)).mul continuous_const)
  have hc : Continuous (fun z : Noise V => partition (profileEnergy p K (sensPin p i h z))) := by
    unfold partition
    exact continuous_finsetSum _ (fun σ _ => Real.continuous_exp.comp (hE σ))
  unfold sensLog
  exact Real.measurable_log.comp hc.measurable

public theorem SensLogIntegrableStep : Parisi.SensLogIntegrableStepStatement := by
  intro hD hR hM hK p V _ _ K i h
  have hK3 := hK.2.2.1
  have hL : Integrable (fun z : Noise V => Real.log (partition (profileEnergy p K z)))
      (sensNoise V) := (hK3 V p K).2.1
  have hz : Integrable (fun z : Noise V => z (Sum.inl i)) (sensNoise V) :=
    (hM (Features V)).1 (Sum.inl i)
  have hd : ∀ z : Noise V, ∀ t : ℝ, HasDerivAt (fun s => sensLog p K i s z)
      (sensMag (amplitudes p K) (Sum.inl i) (sensPin p i t z)) t :=
    fun z t => hD p V K i z t
  have hb : ∀ z : Noise V, ∀ t : ℝ,
      |sensMag (amplitudes p K) (Sum.inl i) (sensPin p i t z)| ≤ 1 :=
    fun z t => (hR V (amplitudes p K) (Sum.inl i)).2.1 (sensPin p i t z)
  have hbound : ∀ z : Noise V, |sensLog p K i h z| ≤
      |Real.log (partition (profileEnergy p K z))| + (|h| + Real.sqrt p.γ * |z (Sum.inl i)|) := by
    intro z
    have h1 := sensLog_sub_le p K i z h (Real.sqrt p.γ * z (Sum.inl i)) (hd z) (hb z)
    rw [sensLog_at_sqrt] at h1
    have h2 : |h - Real.sqrt p.γ * z (Sum.inl i)| ≤
        |h| + Real.sqrt p.γ * |z (Sum.inl i)| := by
      calc |h - Real.sqrt p.γ * z (Sum.inl i)|
          ≤ |h| + |Real.sqrt p.γ * z (Sum.inl i)| := abs_sub _ _
        _ = |h| + Real.sqrt p.γ * |z (Sum.inl i)| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h3 := abs_sub_abs_le_abs_sub (sensLog p K i h z)
      (Real.log (partition (profileEnergy p K z)))
    linarith
  have hdom : Integrable (fun z : Noise V =>
      |Real.log (partition (profileEnergy p K z))| + (|h| + Real.sqrt p.γ * |z (Sum.inl i)|))
      (sensNoise V) :=
    (hL.abs).add ((integrable_const _).add ((hz.abs).const_mul _))
  have hmeas := sensLog_measurable p K i h
  exact ⟨hmeas, hdom.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact hbound z))⟩

end Parisi.Sensitivity.Proofs
