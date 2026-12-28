module
public import Parisi.AuxPath.Statements.Sampling

namespace Parisi.AuxPath.Proofs

open MeasureTheory

variable {d : Parisi.Dim} {L : Parisi.Side}

private lemma leafInt_eq_markedSum
    (hpt : ∀ (H : Parisi.AuxPath.Cube d L → ℝ) (s : ℝ)
      (F : Parisi.AuxPath.Pay d L (Parisi.Spatial.depth d)) (t : ℝ)
      (τ : Parisi.Spatial.Tree d L) (α : Parisi.Spatial.Leaves d),
      Real.exp (Parisi.AuxPath.payout H s 0 F t (Parisi.Cascade.pathMarks α τ.2)) =
        Parisi.AuxPath.sampPart H s F t τ α)
    (H : Parisi.AuxPath.Cube d L → ℝ) (s : ℝ)
    (F : Parisi.AuxPath.Pay d L (Parisi.Spatial.depth d)) (t : ℝ) (τ : Parisi.Spatial.Tree d L) :
    ∫ α, Parisi.AuxPath.sampPart H s F t τ α ∂τ.1.toMeasure =
      Parisi.Cascade.markedSum (Parisi.AuxPath.payout H s 0 F t) τ.1 τ.2 := by
  unfold Parisi.Cascade.markedSum
  congr 1
  funext α
  exact (hpt H s F t τ α).symm

public theorem auxPathSampMarked : Parisi.auxPathSampMarkedStatement := by
  unfold Parisi.auxPathSampMarkedStatement
  intro hAlign hMark d L hValid H s F t hEnv
  obtain ⟨hExp, hPt⟩ := hAlign d L
  have hMk := hMark (Parisi.Spatial.depth d) (Parisi.Spatial.exponent d) hValid
    (Parisi.Spatial.Vec d L) (fun _ => Parisi.iid (Parisi.Torus d L))
    (Parisi.AuxPath.payout H s 0 F t) hEnv
  obtain ⟨hAe, -, -, hLog, hEq⟩ := hMk
  unfold Parisi.Spatial.treeLaw
  have hpt : ∀ τ : Parisi.Spatial.Tree d L,
      ∫ α, Parisi.AuxPath.sampPart H s F t τ α ∂τ.1.toMeasure =
        Parisi.Cascade.markedSum (Parisi.AuxPath.payout H s 0 F t) τ.1 τ.2 :=
    fun τ => leafInt_eq_markedSum hPt H s F t τ
  have hL : ∀ τ : Parisi.Spatial.Tree d L, Parisi.AuxPath.sampLog H s F t τ =
      Real.log (Parisi.Cascade.markedSum (Parisi.AuxPath.payout H s 0 F t) τ.1 τ.2) := by
    intro τ
    unfold Parisi.AuxPath.sampLog
    rw [hpt τ]
  have hLfun : Parisi.AuxPath.sampLog H s F t = fun τ =>
      Real.log (Parisi.Cascade.markedSum (Parisi.AuxPath.payout H s 0 F t) τ.1 τ.2) :=
    funext hL
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hAe] with τ hτ
    have hfun : Parisi.AuxPath.sampPart H s F t τ = fun α =>
        Real.exp (Parisi.AuxPath.payout H s 0 F t (Parisi.Cascade.pathMarks α τ.2)) :=
      funext fun α => (hPt H s F t τ α).symm
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hτ.1
    · rw [hpt τ]
      exact hτ.2
  · rw [hLfun]
    exact hLog
  · simp only [hL]
    unfold Parisi.AuxPath.curve
    rw [hExp]
    exact hEq

end Parisi.AuxPath.Proofs
