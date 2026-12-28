module
public import Parisi.Profile.Statements.Blocks

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

private lemma profileMix_toMeasure_eq {V : Type} [Fintype V] [DecidableEq V]
    (p : Parisi.Parameters) (K : Parisi.Profile V) (i : V) :
    (Parisi.profileMix p K i).toMeasure =
      (Parisi.profileEnvMeasure i).map (Parisi.profileNu p K i) := by
  rfl

private lemma log_coshMean_comp_eq {V : Type} [Fintype V] [DecidableEq V]
    (p : Parisi.Parameters) (K : Parisi.Profile V) (i : V) (h : ℝ)
    (hcosh : ∀ e, Parisi.Cascade.coshMean h (Parisi.profileNu p K i e) = Parisi.profileCosh p K i h e) :
    (fun e => Real.log (Parisi.Cascade.coshMean h (Parisi.profileNu p K i e))) =
      fun e => Real.log (Parisi.profileCosh p K i h e) := by
  funext e
  rw [hcosh e]

public theorem profileMixLog : Parisi.profileMixLogStatement := by
  unfold Parisi.profileMixLogStatement
  intro p V _ _ K i h hmeas hcosh hint
  have hmix := profileMix_toMeasure_eq p K i

  have hg : AEStronglyMeasurable (fun ν => Real.log (Parisi.Cascade.coshMean h ν))
      ((Parisi.profileEnvMeasure i).map (Parisi.profileNu p K i)) := by
    rw [← hmix]
    exact hint.aestronglyMeasurable
  have hf : AEMeasurable (Parisi.profileNu p K i) (Parisi.profileEnvMeasure i) :=
    hmeas.aemeasurable

  have hcomp : Integrable (fun e => Real.log (Parisi.Cascade.coshMean h (Parisi.profileNu p K i e)))
      (Parisi.profileEnvMeasure i) := by
    have hmap : Integrable (fun ν => Real.log (Parisi.Cascade.coshMean h ν))
        ((Parisi.profileEnvMeasure i).map (Parisi.profileNu p K i)) := by
      rw [← hmix]
      exact hint
    exact (integrable_map_measure hg hf).mp hmap
  have hlog : Integrable (fun e => Real.log (Parisi.profileCosh p K i h e))
      (Parisi.profileEnvMeasure i) := by
    rw [← log_coshMean_comp_eq p K i h hcosh]
    exact hcomp
  refine ⟨hlog, ?_⟩

  have hint_eq : (∫ ν, Real.log (Parisi.Cascade.coshMean h ν) ∂(Parisi.profileMix p K i).toMeasure) =
      ∫ e, Real.log (Parisi.profileCosh p K i h e) ∂(Parisi.profileEnvMeasure i) := by
    rw [hmix, integral_map hf hg]
    simp only [hcosh]

  rw [hint_eq]
  unfold Parisi.Local.siteI
  exact integral_prod (fun e => Real.log (Parisi.profileCosh p K i h e)) hlog

end Parisi.Profile.Proofs
