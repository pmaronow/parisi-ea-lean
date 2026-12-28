module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

open Parisi

private theorem twist_flip_eq {d : Dim} {L : Side} (a y : Spatial.Vec d L)
    (A : Finset (Parisi.Torus d L)) (σ : Parisi.Spin (Parisi.Torus d L))
    (ha : ∀ x ∈ A, a x = 0) :
    Spatial.twist a y (Parisi.PC.Mom.flip A σ) = Spatial.twist a y σ := by
  unfold Spatial.twist
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · simp [ha x hx]
  · simp [Parisi.PC.Mom.flip, hx]

private theorem amp_eq_zero_of_mem {d : Dim} {L : Side} (i : Spatial.System)
    {B A : Finset (Parisi.Torus d L)} (hAB : A ⊆ B) {x : Parisi.Torus d L} (hx : x ∈ A) :
    Spatial.amp d L i B x = 0 := by
  simp [Spatial.amp, hAB hx]

private theorem extra_flip_eq {d : Dim} {L : Side} (i : Spatial.System)
    {B A : Finset (Parisi.Torus d L)} (hAB : A ⊆ B) (τ : Spatial.Tree d L)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    Spatial.extra (Spatial.amp d L i B) τ (Parisi.PC.Mom.flip A σ) =
      Spatial.extra (Spatial.amp d L i B) τ σ := by
  have h : ∀ α : Spatial.Leaves d,
      Spatial.twist (Spatial.amp d L i B) (Spatial.leafField τ α) (Parisi.PC.Mom.flip A σ) =
        Spatial.twist (Spatial.amp d L i B) (Spatial.leafField τ α) σ := fun α =>
    twist_flip_eq _ _ A σ (fun _ hx => amp_eq_zero_of_mem i hAB hx)
  unfold Spatial.extra
  simp only [h]

private theorem removed_eq {d : Dim} {L : Side} (p : Parisi.Parameters) (i : Spatial.System)
    (B : Finset (Parisi.Torus d L)) (e : Spatial.Env d L) (σ : Parisi.Spin (Parisi.Torus d L)) :
    Parisi.PC.Mom.removedEnergy p i B e σ =
      (∑ f, Parisi.amplitudes p (Parisi.torusK d L) f * e.1 f * Parisi.feature σ f) +
        Real.log (Spatial.extra (Spatial.amp d L i B) e.2 σ) :=
  rfl

private theorem site_term {d : Dim} {L : Side} (p : Parisi.Parameters)
    {B A : Finset (Parisi.Torus d L)} (hAB : A ⊆ B) (e : Spatial.Env d L)
    (σ : Parisi.Spin (Parisi.Torus d L)) (f : Parisi.Features (Parisi.Torus d L)) :
    Parisi.amplitudes p (Parisi.torusK d L) f * (Parisi.PC.Mom.erase B e).1 f *
        Parisi.feature (Parisi.PC.Mom.flip A σ) f =
      Parisi.amplitudes p (Parisi.torusK d L) f * (Parisi.PC.Mom.erase B e).1 f *
          Parisi.feature σ f +
        Parisi.PC.Mom.deltaVec p A σ f * e.1 f := by
  rcases f with x | e0
  · by_cases hx : x ∈ A
    · simp [Parisi.PC.Mom.erase, Parisi.PC.Mom.deltaVec, hAB hx]
    · simp [Parisi.PC.Mom.flip, Parisi.feature, Parisi.PC.Mom.deltaVec, hx]
  · simp only [Parisi.PC.Mom.erase, Parisi.feature, Parisi.PC.Mom.deltaVec, Sum.elim_inr]
    ring

private theorem profile_flip {d : Dim} {L : Side} (p : Parisi.Parameters)
    {B A : Finset (Parisi.Torus d L)} (hAB : A ⊆ B) (e : Spatial.Env d L)
    (σ : Parisi.Spin (Parisi.Torus d L)) :
    (∑ f, Parisi.amplitudes p (Parisi.torusK d L) f * (Parisi.PC.Mom.erase B e).1 f *
        Parisi.feature (Parisi.PC.Mom.flip A σ) f) =
      (∑ f, Parisi.amplitudes p (Parisi.torusK d L) f * (Parisi.PC.Mom.erase B e).1 f *
          Parisi.feature σ f) +
        Parisi.PC.Mom.linForm (Parisi.PC.Mom.deltaVec p A σ) e.1 := by
  simp only [site_term p hAB e σ, Finset.sum_add_distrib, Parisi.PC.Mom.linForm]

public theorem PCMomEnergy : Parisi.PCMomEnergyStatement := by
  unfold Parisi.PCMomEnergyStatement
  intro p d L B A hAB i e σ
  rw [removed_eq p i B (Parisi.PC.Mom.erase B e) (Parisi.PC.Mom.flip A σ),
    removed_eq p i B (Parisi.PC.Mom.erase B e) σ,
    extra_flip_eq i hAB, profile_flip p hAB e σ]
  ring

end Parisi.PinCoefficients.Proofs
