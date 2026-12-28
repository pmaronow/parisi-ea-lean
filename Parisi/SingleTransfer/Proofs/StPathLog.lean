module
public import Parisi.SingleTransfer.Statements.Symmetry

namespace Parisi.SingleTransfer.Proofs

open Parisi Parisi.Spatial Parisi.ST

private theorem signed_smul {d : Dim} {L : Side} {U : Vec d L → Vec d L}
    (hU : Parisi.ST.Signed U) (c : ℝ) (v : Vec d L) :
    U (fun a => c * v a) = fun a => c * U v a := by
  obtain ⟨π, ε, _, h⟩ := hU
  funext x
  simp only [h]
  ring

private theorem pathAt_signed {d : Dim} {L : Side} {U : Vec d L → Vec d L}
    (hU : Parisi.ST.Signed U) (P : Path d L) (k : ℕ) :
    pathAt (fun i => U (P i)) k = U (pathAt P k) := by
  obtain ⟨π, ε, _, h⟩ := hU
  funext x
  simp only [pathAt, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

private theorem noisePart_jointMap {d : Dim} {L : Side} (R : W d L → W d L)
    (U : Vec d L → Vec d L) (z : Inputs d L → ℝ) :
    noisePart (jointMap R U z) = R (noisePart z) := by
  funext i
  rfl

private theorem pathPart_jointMap {d : Dim} {L : Side} (R : W d L → W d L)
    (U : Vec d L → Vec d L) (z : Inputs d L → ℝ) :
    pathPart (jointMap R U z) = fun i => U (pathPart z i) := by
  funext i x
  rfl

private theorem levelFun_jointMap {d : Dim} {L : Side} {p : Parameters}
    {R : W d L → W d L} {U : Vec d L → Vec d L} (hU : Parisi.ST.Signed U)
    (hb : ∀ w s j x, backward (profileEnergy p (torusK d L) (R w)) s j (U x) =
      backward (profileEnergy p (torusK d L) w) s j x)
    (z : Inputs d L → ℝ) (s : ℝ) (k : ℕ) :
    levelFun p (jointMap R U z) s k (fun a => s * pathAt (pathPart (jointMap R U z)) k a) =
      levelFun p z s k (fun a => s * pathAt (pathPart z) k a) := by
  have key := hb (noisePart z) s (depth d - k) (fun a => s * pathAt (pathPart z) k a)
  rw [signed_smul hU s (pathAt (pathPart z) k)] at key
  unfold levelFun
  rw [noisePart_jointMap, pathPart_jointMap, pathAt_signed hU (pathPart z) k]
  exact key

private theorem twist_scale {d : Dim} {L : Side} (c : ℝ) (y : Vec d L)
    (σ : Spin (Torus d L)) :
    twist (fun _ => c) y σ = c * twist (fun _ => 1) y σ := by
  unfold twist
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem terminal_jointMap {d : Dim} {L : Side} {R : W d L → W d L}
    {U : Vec d L → Vec d L} {q : X d L → X d L} (hU : Parisi.ST.Signed U)
    (hT : ∀ x σ, twist (fun _ => 1) (U x) (q σ) = twist (fun _ => 1) x σ)
    (z : Inputs d L → ℝ) (s : ℝ) (σ : Spin (Torus d L)) :
    twist (fun _ => s) (pathAt (pathPart (jointMap R U z)) (depth d)) (q σ) =
      twist (fun _ => s) (pathAt (pathPart z) (depth d)) σ := by
  rw [pathPart_jointMap, pathAt_signed hU (pathPart z) (depth d), twist_scale s,
    twist_scale s, hT]

public theorem StPathLog : Parisi.StPathLogStatement := by
  unfold Parisi.StPathLogStatement
  intro p d L R U q hc hb s z σ
  obtain ⟨_, hU, _, hE, hT⟩ := hc
  have hE' : profileEnergy p (torusK d L) (noisePart (jointMap R U z)) (q σ) =
      profileEnergy p (torusK d L) (noisePart z) σ := by
    rw [noisePart_jointMap]
    exact hE (noisePart z) σ
  have hsum : (∑ k ∈ Finset.range (levels d),
      levelFun p (jointMap R U z) s k (fun a => s * pathAt (pathPart (jointMap R U z)) k a)) =
      ∑ k ∈ Finset.range (levels d), levelFun p z s k (fun a => s * pathAt (pathPart z) k a) :=
    Finset.sum_congr rfl (fun k _ => levelFun_jointMap hU hb z s k)
  unfold pathLog
  dsimp only
  rw [hE', terminal_jointMap hU hT z s σ, hsum]

end Parisi.SingleTransfer.Proofs
