module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open scoped Classical

variable {d : Parisi.Dim} {L : Parisi.Side}

private lemma scaleAt_inl_zero (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (y : B → ℝ) (u : Parisi.Torus d L) (hu : u ∉ B) :
    Parisi.PC.scaleAt p B y (Sum.inl u) = 0 := by
  simp [Parisi.PC.scaleAt, hu]

private lemma scaleAt_inr_zero (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (y : B → ℝ) (e : Parisi.Edge (Parisi.Torus d L)) :
    Parisi.PC.scaleAt p B y (Sum.inr e) = 0 := by
  simp [Parisi.PC.scaleAt]

private lemma likelihood_shift_of (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (a z : Parisi.Noise (Parisi.Torus d L))
    (ha_inl : ∀ u ∉ B, a (Sum.inl u) = 0)
    (ha_inr : ∀ e : Parisi.Edge (Parisi.Torus d L), a (Sum.inr e) = 0) :
    Parisi.Spatial.likelihood p B (z + a) = Parisi.Spatial.likelihood p B z := by
  unfold Parisi.Spatial.likelihood
  refine Finset.prod_congr rfl fun u hu => ?_
  have hu' : u ∉ B := Finset.mem_compl.mp hu
  have hsite : (z + a) (Sum.inl u) = z (Sum.inl u) := by
    rw [Pi.add_apply, ha_inl u hu', add_zero]
  have htilt : Parisi.Spatial.tiltField p B u (z + a) = Parisi.Spatial.tiltField p B u z := by
    unfold Parisi.Spatial.tiltField
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Pi.add_apply, ha_inr e, add_zero]
  simp only [hsite, htilt]

private lemma incident_shift_of (B : Finset (Parisi.Torus d L))
    (a z : Parisi.Noise (Parisi.Torus d L))
    (ha_inr : ∀ e : Parisi.Edge (Parisi.Torus d L), a (Sum.inr e) = 0) :
    ∀ c ∈ Parisi.Spatial.incident B, (z + a) c = z c := by
  intro c hc
  rcases c with x | e
  · simp [Parisi.Spatial.incident] at hc
  · rw [Pi.add_apply, ha_inr e, add_zero]

public theorem PCGridInvariant : Parisi.PCGridInvariantStatement := by
  unfold Parisi.PCGridInvariantStatement
  intro p d L B W y hW z
  unfold Parisi.Spatial.incidentWeight at hW
  obtain ⟨_, hWinv⟩ := hW
  have hL := likelihood_shift_of p B (Parisi.PC.scaleAt p B y) z
    (fun u hu => scaleAt_inl_zero p B y u hu) (fun e => scaleAt_inr_zero p B y e)
  have hI := hWinv (z + Parisi.PC.scaleAt p B y) z
    (incident_shift_of B (Parisi.PC.scaleAt p B y) z (fun e => scaleAt_inr_zero p B y e))
  rw [hL, hI]

end Parisi.PinCoefficients.Proofs
