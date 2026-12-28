module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

private theorem torusDist_addLeft {d : Parisi.Dim} {L : Parisi.Side} (x a b : Parisi.Torus d L) :
    Parisi.torusDist (x + a) (x + b) = Parisi.torusDist a b := by
  unfold Parisi.torusDist
  simp only [Pi.add_apply, add_sub_add_left_eq_sub]

private theorem torusK_addLeft {d : Parisi.Dim} {L : Parisi.Side} (x a b : Parisi.Torus d L) :
    Parisi.torusK d L (x + a) (x + b) = Parisi.torusK d L a b := by
  simp only [Parisi.torusK, torusDist_addLeft]

private theorem act_addLeft {d : Parisi.Dim} {L : Parisi.Side} (x : Parisi.Torus d L)
    (v : Parisi.Spatial.Vec d L) (y : Parisi.Torus d L) :
    Parisi.Spatial.act (Parisi.torusK d L) (fun z => v (x + z)) y =
      Parisi.Spatial.act (Parisi.torusK d L) v (x + y) := by
  have h := Equiv.sum_comp (Equiv.addLeft x) (fun w => Parisi.torusK d L (x + y) w * v w)
  simp only [Equiv.coe_addLeft] at h
  unfold Parisi.Spatial.act
  rw [← h]
  apply Finset.sum_congr rfl
  intro z _
  rw [torusK_addLeft]

private theorem row_addLeft {d : Parisi.Dim} {L : Parisi.Side} (s x : Parisi.Torus d L)
    (a b : ℕ) (σ : Parisi.Spatial.Config d L) :
    Parisi.Spatial.row s a b (fun c => σ c ∘ Equiv.addLeft x) 0 = Parisi.Spatial.row s a b σ x := by
  have hu : Parisi.u (fun c => σ c ∘ Equiv.addLeft x) a b = fun z => Parisi.u σ a b (x + z) :=
    rfl
  have h0 : Parisi.Spatial.act (Parisi.torusK d L) (fun z => Parisi.u σ a b (x + z)) 0 =
      Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a b) x := by
    rw [act_addLeft, add_zero]
  have hs : Parisi.Spatial.act (Parisi.torusK d L) (fun z => Parisi.u σ a b (x + z)) s =
      Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a b) (x + s) :=
    act_addLeft x (Parisi.u σ a b) s
  simp only [Parisi.Spatial.row, Parisi.Spatial.raw, Parisi.Spatial.phiDiff,
    Parisi.Spatial.diff, hu, zero_add, add_zero]
  rw [h0, hs]

private theorem sRScorePower_addLeft {d : Parisi.Dim} {L : Parisi.Side} (m : ℕ)
    (x s : Parisi.Torus d L) :
    (fun σ : Parisi.Spatial.Config d L =>
        Parisi.sRScorePower m 0 s 0 1 (fun a => σ a ∘ Equiv.addLeft x)) =
      Parisi.sRScorePower m x s 0 1 := by
  funext σ
  simp only [Parisi.sRScorePower, row_addLeft]

public theorem SRScoreTranslate : Parisi.SRScoreTranslateStatement := by
  unfold Parisi.SRScoreTranslateStatement
  intro p d L i haux m x s hF
  unfold Parisi.Spatial.auxFacts at haux
  obtain ⟨-, -, -, -, -, -, -, hperm⟩ := haux
  have key := hperm i ∅ 2 (Parisi.sRScorePower m 0 s 0 1) hF (Equiv.addLeft x)
    (fun a b => torusDist_addLeft x a b)
  rw [Finset.image_empty, sRScorePower_addLeft] at key
  rw [key]
  rfl

end Parisi.SwapRemainder.Proofs
