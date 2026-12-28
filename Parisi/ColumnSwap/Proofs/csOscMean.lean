module
public import Parisi.ColumnSwap.Statements.Exchange

namespace Parisi.ColumnSwap.Proofs

open Parisi Parisi.Spatial Parisi.ColumnSwap

private theorem csOscMean_mean_abs_le {V : Type} [Fintype V] (e g : V → ℝ)
    (h : ∀ x, |e x| ≤ g x) : |mean e| ≤ mean g := by
  unfold mean
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => h x))
    (Nat.cast_nonneg _)

private theorem csOscMean_expect_abs_le {p : Parameters} {i : System} {d : Dim} {L : Side}
    {n : ℕ} (hl : laws p i d L n) (B : Finset (Torus d L)) (f g : Test d L) (a : ℝ)
    (hf : First n f) (hg : First n g) (h : ∀ σ, |f σ| ≤ a * g σ) :
    |expect p i B f| ≤ a * expect p i B g := by
  obtain ⟨h0, _, hrep⟩ := hl B
  rw [hrep f hf, hrep g hg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  calc |(ColumnSwap.table p i B s) * f (ColumnSwap.pad s)|
      = (ColumnSwap.table p i B s) * |f (ColumnSwap.pad s)| := by
        rw [abs_mul, abs_of_nonneg (h0 s)]
    _ ≤ (ColumnSwap.table p i B s) * (a * g (ColumnSwap.pad s)) :=
        mul_le_mul_of_nonneg_left (h _) (h0 s)
    _ = a * ((ColumnSwap.table p i B s) * g (ColumnSwap.pad s)) := by ring

public theorem csOscMean : Parisi.csOscMeanStatement := by
  intro p i d L n hl F G s a ha hG hS _hF hbd
  have hsp : ∀ x : Torus d L, shiftPins x (∅ : Finset (Torus d L)) = ∅ := by
    intro x
    simp [shiftPins]
  have hpt : ∀ x : Torus d L,
      |expect p i (shiftPins x ∅) (fun σ => G σ x)|
        ≤ a * expect p i ∅ (fun σ => shiftedOsc F s σ x) := by
    intro x
    rw [hsp x]
    exact csOscMean_expect_abs_le hl ∅ _ _ a (hG x) (hS x) (fun σ => hbd σ x)
  have hmean : |avg p i ∅ G|
      ≤ mean (fun x => a * expect p i ∅ (fun σ => shiftedOsc F s σ x)) := by
    unfold avg
    exact csOscMean_mean_abs_le _ _ hpt
  have hscale : mean (fun x => a * expect p i ∅ (fun σ => shiftedOsc F s σ x))
      = a * mean (fun x => expect p i ∅ (fun σ => shiftedOsc F s σ x)) := by
    unfold mean
    dsimp only
    rw [← mul_div_assoc, Finset.mul_sum]
  have hosc : mean (fun x => expect p i ∅ (fun σ => shiftedOsc F s σ x)) ≤ osc p i F := by
    unfold osc
    exact Finset.le_sup' (fun s' : Torus d L => mean (fun x => expect p i ∅
      (fun σ => Real.sqrt (∑ y, (F σ x - swapTest y (y + s') (fun τ => F τ x) σ) ^ 2))))
      (Finset.mem_univ s)
  refine hmean.trans ?_
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hosc ha

end Parisi.ColumnSwap.Proofs
