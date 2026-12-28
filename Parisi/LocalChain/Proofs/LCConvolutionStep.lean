module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

private theorem mulKQ_symm {d : Parisi.Dim} {L : Parisi.Side}
    (K Q : Parisi.Spatial.Mat d L)
    (hK : ∀ x y, K x y = K y x) (hQ : ∀ x y, Q x y = Q y x)
    (hc : Parisi.Spatial.mul Q K = Parisi.Spatial.mul K Q) :
    ∀ x y, Parisi.Spatial.mul K Q x y = Parisi.Spatial.mul K Q y x := by
  intro x y
  calc Parisi.Spatial.mul K Q x y = Parisi.Spatial.mul Q K x y := by rw [hc]
    _ = ∑ z, Q x z * K z y := rfl
    _ = ∑ z, K y z * Q z x := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [hK y z, hQ z x]
        ring
    _ = Parisi.Spatial.mul K Q y x := rfl

private theorem identity_comm {d : Parisi.Dim} {L : Parisi.Side} (x y : Parisi.Torus d L) :
    Parisi.Spatial.identity d L x y = Parisi.Spatial.identity d L y x := by
  unfold Parisi.Spatial.identity
  by_cases h : x = y
  · subst h
    rfl
  · simp [h, Ne.symm h]

private theorem identity_add {d : Parisi.Dim} {L : Parisi.Side} (x y z : Parisi.Torus d L) :
    Parisi.Spatial.identity d L (x + z) (y + z) = Parisi.Spatial.identity d L x y := by
  unfold Parisi.Spatial.identity
  simp only [add_left_inj]

private theorem identity_sub {d : Parisi.Dim} {L : Parisi.Side} (a x y : Parisi.Torus d L) :
    Parisi.Spatial.identity d L (a - x) (a - y) = Parisi.Spatial.identity d L x y := by
  unfold Parisi.Spatial.identity
  simp only [sub_right_inj]

private theorem combine_conv {d : Parisi.Dim} {L : Parisi.Side} (A : Parisi.Spatial.Mat d L)
    (c : ℝ)
    (hs : ∀ x y, A x y = A y x) (ht : ∀ x y z, A (x + z) (y + z) = A x y)
    (hr : ∀ x y a, A (a - x) (a - y) = A x y) :
    (∀ x y, A x y + c * Parisi.Spatial.identity d L x y =
      A y x + c * Parisi.Spatial.identity d L y x) ∧
    (∀ x y z, A (x + z) (y + z) + c * Parisi.Spatial.identity d L (x + z) (y + z) =
      A x y + c * Parisi.Spatial.identity d L x y) ∧
    (∀ x y a, A (a - x) (a - y) + c * Parisi.Spatial.identity d L (a - x) (a - y) =
      A x y + c * Parisi.Spatial.identity d L x y) := by
  refine ⟨fun x y => ?_, fun x y z => ?_, fun x y a => ?_⟩
  · rw [hs x y, identity_comm x y]
  · rw [ht x y z, identity_add x y z]
  · rw [hr x y a, identity_sub a x y]

public theorem LCConvolutionStep : Parisi.LCConvolutionStepStatement := by
  intro hKern hMul d L s q hq
  dsimp only
  obtain ⟨⟨hKs, -, -⟩, hKt, hKr⟩ := hKern (d := d) (L := L)
  cases q with
  | false =>
    have hS : Parisi.Spatial.SpectrumFacts d L := hq rfl
    have hQ : Parisi.Spatial.IsProjection (Parisi.Spatial.low d L) := by
      unfold Parisi.Spatial.SpectrumFacts at hS
      exact hS.2.2.2.2.1
    obtain ⟨hQs, -, -, hQt, hQn, hQc⟩ := hQ
    have hQr : ∀ x y a, Parisi.Spatial.low d L (a - x) (a - y) = Parisi.Spatial.low d L x y := by
      intro x y a
      rw [sub_eq_neg_add a x, sub_eq_neg_add a y, hQt (-x) (-y) a, hQn x y]
    have hKQt : ∀ x y z,
        Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) (x + z) (y + z) =
          Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) x y :=
      fun x y z => (hMul (d := d) (L := L) (Parisi.torusK d L) (Parisi.Spatial.low d L)
        (Parisi.torusK d L) (Parisi.Spatial.low d L) (Equiv.addRight z)
        (fun x y => (hKt x y z).symm) (fun x y => (hQt x y z).symm) x y).symm
    have hKQr : ∀ x y a,
        Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) (a - x) (a - y) =
          Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L) x y :=
      fun x y a => (hMul (d := d) (L := L) (Parisi.torusK d L) (Parisi.Spatial.low d L)
        (Parisi.torusK d L) (Parisi.Spatial.low d L) (Equiv.subLeft a)
        (fun x y => (hKr x y a).symm) (fun x y => (hQr x y a).symm) x y).symm
    exact combine_conv (Parisi.Spatial.mul (Parisi.torusK d L) (Parisi.Spatial.low d L))
      (Parisi.torusK d L 0 s)
      (mulKQ_symm (Parisi.torusK d L) (Parisi.Spatial.low d L) hKs hQs hQc) hKQt hKQr
  | true =>
    exact combine_conv (Parisi.torusK d L) (Parisi.torusK d L 0 s) hKs hKt hKr

end Parisi.LocalChain.Proofs

public theorem Parisi.LCConvolutionStep : Parisi.LCConvolutionStepStatement :=
  Parisi.LocalChain.Proofs.LCConvolutionStep
