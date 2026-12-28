module
public import Parisi.PinnedPairing.Statements.Fields

namespace Parisi.PinnedPairing.Proofs

private theorem torusDist_comm_aux {d : Dim} {L : Side} (x y : Parisi.Torus d L) :
    Parisi.torusDist x y = Parisi.torusDist y x := by
  unfold Parisi.torusDist
  exact Finset.sum_congr rfl fun i _ => min_comm _ _

private theorem torusK_comm_aux {d : Dim} {L : Side} (x y : Parisi.Torus d L) :
    Parisi.torusK d L x y = Parisi.torusK d L y x := by
  dsimp only [Parisi.torusK]
  rw [torusDist_comm_aux x y]

private theorem low_isProjection_aux {d : Dim} {L : Side}
    (hS : Parisi.Spatial.SpectrumFacts d L) :
    Parisi.Spatial.IsProjection (Parisi.Spatial.low d L) := by
  obtain ⟨-, -, -, -, hQ, -⟩ := hS
  exact hQ

private theorem mul_low_comm_aux {d : Dim} {L : Side}
    (hQ : Parisi.Spatial.IsProjection (Parisi.Spatial.low d L))
    (x y : Parisi.Torus d L) :
    Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) x y =
      Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) y x := by
  obtain ⟨hQs, -, -, -, -, hcomm⟩ := hQ
  calc Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) x y
      = Parisi.Spatial.mul (Parisi.Spatial.low d L) (Parisi.torusK d L) x y :=
        (congrFun (congrFun hcomm x) y).symm
    _ = ∑ z, Parisi.Spatial.low d L x z * Parisi.torusK d L z y := rfl
    _ = ∑ z, Parisi.torusK d L y z * Parisi.Spatial.low d L z x :=
        Finset.sum_congr rfl fun z _ => by
          rw [hQs x z, torusK_comm_aux z y, mul_comm]
    _ = Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) y x := rfl

private theorem convolve_false_aux {d : Dim} {L : Side} (s x y : Parisi.Torus d L) :
    Parisi.Spatial.convolve s false x y =
      Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) x y +
        Parisi.torusK d L 0 s * Parisi.Spatial.identity d L x y := rfl

private theorem identity_comm_aux {d : Dim} {L : Side} (x y : Parisi.Torus d L) :
    Parisi.Spatial.identity d L x y = Parisi.Spatial.identity d L y x := by
  dsimp only [Parisi.Spatial.identity]
  by_cases h : x = y
  · subst h
    rfl
  · simp [h, Ne.symm h]

private theorem diag_comm_aux {d : Dim} {L : Side} (v : Parisi.Spatial.Vec d L)
    (x y : Parisi.Torus d L) :
    Parisi.Spatial.diag v x y = Parisi.Spatial.diag v y x := by
  dsimp only [Parisi.Spatial.diag]
  by_cases h : x = y
  · subst h
    rfl
  · simp [h, Ne.symm h]

public theorem ppSymmetric : Parisi.ppSymmetricStatement := by
  unfold Parisi.ppSymmetricStatement
  intro d L hS σ f x y
  cases f with
  | conv s =>
    show Parisi.Spatial.convolve s false x y = Parisi.Spatial.convolve s false y x
    rw [convolve_false_aux s x y, convolve_false_aux s y x,
      mul_low_comm_aux (low_isProjection_aux hS) x y, identity_comm_aux x y]
  | mult C =>
    show Parisi.Spatial.diag (C.value σ) x y = Parisi.Spatial.diag (C.value σ) y x
    exact diag_comm_aux _ x y

end Parisi.PinnedPairing.Proofs
