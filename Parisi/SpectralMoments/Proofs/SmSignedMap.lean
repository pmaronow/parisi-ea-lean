module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

private theorem smSigned_left {d : Dim} {L : Side} (π : Equiv.Perm (Parisi.Axis d))
    (b : Parisi.Axis d → Bool) :
    Function.LeftInverse
      (fun y : Parisi.Torus d L => fun j : Parisi.Axis d =>
        if b (π.symm j) then -(y (π.symm j)) else y (π.symm j))
      (Parisi.permuteAxes π b) := by
  intro x
  funext j
  by_cases h : b (π.symm j) <;> simp [Parisi.permuteAxes, h]

private theorem smSigned_right {d : Dim} {L : Side} (π : Equiv.Perm (Parisi.Axis d))
    (b : Parisi.Axis d → Bool) :
    Function.RightInverse
      (fun y : Parisi.Torus d L => fun j : Parisi.Axis d =>
        if b (π.symm j) then -(y (π.symm j)) else y (π.symm j))
      (Parisi.permuteAxes π b) := by
  intro y
  funext i
  by_cases h : b i <;> simp [Parisi.permuteAxes, h]

private theorem smSigned_bijective {d : Dim} {L : Side} (π : Equiv.Perm (Parisi.Axis d))
    (b : Parisi.Axis d → Bool) :
    Function.Bijective (Parisi.permuteAxes (L := L) π b) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, smSigned_left π b, smSigned_right π b⟩

private theorem smSigned_wave {d : Dim} {L : Side} (π : Equiv.Perm (Parisi.Axis d))
    (b : Parisi.Axis d → Bool) (k x : Parisi.Torus d L) :
    Parisi.Spatial.wave (Parisi.permuteAxes π b k) (-(Parisi.permuteAxes π b x)) =
      Parisi.Spatial.wave k (-x) := by
  unfold Parisi.Spatial.wave
  have key : ∀ i : Parisi.Axis d,
      ZMod.stdAddChar ((-(Parisi.permuteAxes π b x)) i * (Parisi.permuteAxes π b k) i) =
        ZMod.stdAddChar ((-x) (π i) * k (π i)) := by
    intro i
    by_cases h : b i <;> simp [Parisi.permuteAxes, h]
  rw [Finset.prod_congr rfl (fun i _ => key i)]
  exact Equiv.prod_comp π (fun i => ZMod.stdAddChar ((-x) i * k i))

public theorem SmSignedMap : Parisi.SmSignedMapStatement := by
  unfold Parisi.SmSignedMapStatement
  intro d L π b
  exact ⟨smSigned_bijective π b, fun k x => smSigned_wave π b k x⟩

end Parisi.SpectralMoments.Proofs
