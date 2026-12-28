module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.AuxPath Parisi.Spatial

private theorem partition_congr_fun {V : Type} [Fintype V] [DecidableEq V]
    (E E' : Spin V → ℝ) (h : ∀ σ, E σ = E' σ) : partition E = partition E' :=
  congrArg partition (funext h)

private theorem payout_shift {d : Dim} {L : Side} {j : ℕ}
    (H B : Cube d L → ℝ) (x : Vec d L) (t : ℝ) :
    payout (fun σ => H σ + t * B σ) 1 x (fun _ _ => (0 : ℝ) : Pay d L j) 0 =
      payout H 1 x (fun _ => B) t := by
  funext w
  unfold payout
  congr 1
  apply partition_congr_fun
  intro σ
  simp only [endEnergy, zero_mul, add_zero]
  ring

public theorem auxPathSpinCurve : Parisi.auxPathSpinCurveStatement := by
  unfold Parisi.auxPathSpinCurveStatement
  intro hwalk d L han H B j hj x
  funext t
  have hgood : goodCurve (fun σ => H σ + t * B σ) 1 j :=
    hwalk d L han (fun σ => H σ + t * B σ) 1 j hj
  have hallowed : allowed (fun _ _ => (0 : ℝ) : Pay d L j) 0 :=
    ⟨le_rfl, measurable_const, fun _ _ => by simp⟩
  have h0 := (hgood x (fun _ _ => (0 : ℝ)) 0 hallowed).1
  unfold spinLine
  calc backward (fun σ => H σ + t * B σ) 1 j x
      = curve (fun σ => H σ + t * B σ) 1 x (fun _ _ => (0 : ℝ)) 0 := h0.symm
    _ = curve H 1 x (fun _ => B) t := by
        unfold curve
        rw [payout_shift]

end Parisi.AuxPath.Proofs
