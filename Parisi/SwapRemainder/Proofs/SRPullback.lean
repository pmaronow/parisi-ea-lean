module
public import Parisi.SwapRemainder.Statements.Tail

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem config_swap_swap (x y : Torus d L) (σ : Config d L) :
    (fun i => (fun j => σ j ∘ Equiv.swap x y) i ∘ Equiv.swap x y) = σ := by
  funext i z
  simp [Function.comp_apply]

private theorem first_swapTest {n : ℕ} {W : Test d L} (hW : First n W) (x y : Torus d L) :
    First n (swapTest x y W) := by
  intro σ τ h
  show W (fun i => σ i ∘ Equiv.swap x y) = W (fun i => τ i ∘ Equiv.swap x y)
  exact hW _ _ (fun i hi => by simp only [h i hi])

private theorem first_sq {n : ℕ} {F : Test d L} (hF : First n F) :
    First n (fun σ => F σ ^ 2) := by
  intro σ τ h
  simp only [hF σ τ h]

private theorem first_abs {n : ℕ} {U V : Test d L} (hU : First n U) (hV : First n V) :
    First n (fun σ => |U σ - V σ|) := by
  intro σ τ h
  simp only [hU σ τ h, hV σ τ h]

private theorem swapTest_sq (x y : Torus d L) (W : Test d L) :
    swapTest x y (fun σ => swapTest x y W σ ^ 2) = fun σ => W σ ^ 2 := by
  funext σ
  show (W (fun i => (fun j => σ j ∘ Equiv.swap x y) i ∘ Equiv.swap x y)) ^ 2 = W σ ^ 2
  rw [config_swap_swap]

private theorem swapTest_abs (x y : Torus d L) (U V : Test d L) :
    swapTest x y (fun σ => |U σ - swapTest x y V σ|) = fun σ => |swapTest x y U σ - V σ| := by
  funext σ
  have h1 : swapTest x y V (fun i => σ i ∘ Equiv.swap x y) = V σ := by
    show V (fun i => (fun j => σ j ∘ Equiv.swap x y) i ∘ Equiv.swap x y) = V σ
    rw [config_swap_swap]
  show |U (fun i => σ i ∘ Equiv.swap x y) - swapTest x y V (fun i => σ i ∘ Equiv.swap x y)|
    = |U (fun i => σ i ∘ Equiv.swap x y) - V σ|
  rw [h1]

public theorem SRPullback : Parisi.SRPullbackStatement := by
  intro d L n x s P Q hQ U W hU hW
  dsimp only
  have hV : First n (swapTest x (x + s) W) := first_swapTest hW x (x + s)
  refine ⟨first_sq hU, first_sq hV, first_abs hU hV, ?_, ?_⟩
  · rw [hQ _ (first_sq hV), swapTest_sq]
  · rw [hQ _ (first_abs hU hV), swapTest_abs]

end Parisi.SwapRemainder.Proofs
