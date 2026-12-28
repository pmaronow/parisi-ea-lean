module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open MeasureTheory
open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma measurable_zeroPins_apply (B : Finset (Torus d L)) (c : Features (Torus d L)) :
    Measurable (fun env : Env d L => PP.zeroPins B env.1 c) := by
  cases c with
  | inl x =>
    by_cases hx : x ∈ B
    · have h : (fun env : Env d L => PP.zeroPins B env.1 (Sum.inl x)) = fun _ => (0 : ℝ) := by
        funext env
        simp [PP.zeroPins, hx]
      rw [h]
      exact measurable_const
    · have h : (fun env : Env d L => PP.zeroPins B env.1 (Sum.inl x)) =
          fun env => env.1 (Sum.inl x) := by
        funext env
        simp [PP.zeroPins, hx]
      rw [h]
      exact (measurable_pi_apply _).comp measurable_fst
  | inr e =>
    have h : (fun env : Env d L => PP.zeroPins B env.1 (Sum.inr e)) =
        fun env => env.1 (Sum.inr e) := by
      funext env
      rfl
    rw [h]
    exact (measurable_pi_apply _).comp measurable_fst

public theorem PPNZeroMeasurable : Parisi.PPNZeroMeasurableStatement := by
  unfold Parisi.PPNZeroMeasurableStatement
  intro p i d L B σ hextra
  have hlog : Measurable (fun env : Env d L => Real.log (extra (amp d L i B) env.2 σ)) :=
    Real.measurable_log.comp (hextra.comp measurable_snd)
  have hsum : Measurable (fun env : Env d L =>
      ∑ e : Features (Torus d L),
        amplitudes p (torusK d L) e * PP.zeroPins B env.1 e * feature σ e) := by
    refine Finset.measurable_fun_sum _ fun e _ => ?_
    exact (measurable_const.mul (measurable_zeroPins_apply B e)).mul measurable_const
  have h : (fun env : Env d L => PP.zeroH p i B env σ) =
      fun env => (∑ e : Features (Torus d L),
        amplitudes p (torusK d L) e * PP.zeroPins B env.1 e * feature σ e) +
        Real.log (extra (amp d L i B) env.2 σ) := rfl
  rw [h]
  exact hsum.add hlog

end Parisi.PinProducts.Proofs
