module
public import Parisi.Concentration.Statements.Density
public import Mathlib.MeasureTheory.Constructions.Pi

namespace Parisi.Concentration.Proofs

open MeasureTheory

private lemma concChange_eq_piCongrLeft {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) :
    Parisi.concChange e =
      (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e : (I → ℝ) → (J → ℝ)) := by
  funext x j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) e x i]
  simp only [Parisi.concChange, Equiv.symm_apply_apply]

private lemma concChange_continuous {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) : Continuous (Parisi.concChange e) := by
  unfold Parisi.concChange
  exact continuous_pi fun j => continuous_apply (e.symm j)

private lemma concChange_measurePreserving {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) :
    MeasurePreserving (Parisi.concChange e) volume volume := by
  rw [concChange_eq_piCongrLeft e]
  exact volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e

private lemma concChange_sqNorm {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (x : I → ℝ) :
    Parisi.Local.sqNorm (Parisi.concChange e x) = Parisi.Local.sqNorm x := by
  unfold Parisi.Local.sqNorm Parisi.concChange
  exact Equiv.sum_comp e.symm (fun i => x i ^ 2)

public theorem ConcVolume : Parisi.ConcVolumeStatement := by
  intro I J _ _ e
  exact ⟨concChange_continuous e, concChange_measurePreserving e, concChange_sqNorm e⟩

end Parisi.Concentration.Proofs
