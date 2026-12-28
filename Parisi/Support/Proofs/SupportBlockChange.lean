module
public import Parisi.Support.Statements.Recurrence

namespace Parisi.Support.Proofs

open MeasureTheory

private theorem relabel_measurable (e : Equiv.Perm ℕ) : Measurable (supportRelabel e) := by
  unfold supportRelabel
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))

private theorem block_continuous (m : ℕ) : Continuous (fun R : Arr => block m R) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j.val).comp (continuous_apply i.val)

private theorem integral_relabel (Λ : Law Arr)
    (hperm : ∀ e : Equiv.Perm ℕ, Λ.map (fun R i j => R (e i) (e j)) = Λ)
    (e : Equiv.Perm ℕ) (H : Arr → ℝ) (hH : Continuous H) :
    ∫ R, H R ∂Λ.toMeasure = ∫ R, H (supportRelabel e R) ∂Λ.toMeasure := by
  have hmeas : Measurable (supportRelabel e) := relabel_measurable e
  have hmap : Λ.toMeasure.map (supportRelabel e) = Λ.toMeasure := by
    have h := congrArg ProbabilityMeasure.toMeasure (hperm e)
    rw [ProbabilityMeasure.toMeasure_map] at h
    exact h
  have hae : AEStronglyMeasurable H (Λ.toMeasure.map (supportRelabel e)) := by
    rw [hmap]
    exact hH.aestronglyMeasurable
  have h := integral_map hmeas.aemeasurable hae
  rw [hmap] at h
  exact h

public theorem SupportBlockChange : Parisi.SupportBlockChangeStatement := by
  intro Λ hΛ m e F D hD
  obtain ⟨-, hperm⟩ := hΛ
  refine ⟨relabel_measurable e, ?_, ?_⟩
  · have hc : Continuous (fun R : Arr => F (block m R)) :=
      F.continuous.comp (block_continuous m)
    calc (∫ R, F (block m R) ∂Λ.toMeasure)
        = ∫ R, F (block m (supportRelabel e R)) ∂Λ.toMeasure :=
          integral_relabel Λ hperm e _ hc
      _ = ∫ R, D R ∂Λ.toMeasure := integral_congr_ae (ae_of_all _ hD)
  · intro f i
    have hc : Continuous (fun R : Arr => F (block m R) * f (R 0 i)) :=
      (F.continuous.comp (block_continuous m)).mul
        (f.continuous.comp ((continuous_apply i).comp (continuous_apply 0)))
    calc (∫ R, F (block m R) * f (R 0 i) ∂Λ.toMeasure)
        = ∫ R, F (block m (supportRelabel e R)) * f (supportRelabel e R 0 i) ∂Λ.toMeasure :=
          integral_relabel Λ hperm e _ hc
      _ = ∫ R, D R * f (R (e 0) (e i)) ∂Λ.toMeasure :=
          integral_congr_ae (ae_of_all _ fun R =>
            congrArg (fun x => x * f (R (e 0) (e i))) (hD R))

end Parisi.Support.Proofs

public theorem Parisi.SupportBlockChange : Parisi.SupportBlockChangeStatement :=
  Parisi.Support.Proofs.SupportBlockChange
