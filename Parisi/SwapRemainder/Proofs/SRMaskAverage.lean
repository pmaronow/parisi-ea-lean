module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma taylorTail_zero_test (p : Parameters) (i : System) (m : ℕ) (x s : Torus d L) :
    taylorTail p i m x s (fun _ => 0) = 0 := by
  have hA : along p i ∅ x s (fun _ => (0:ℝ)) = fun _ : ℝ => (0:ℝ) := by
    funext θ
    simp [along, markedAverage]
  simp [taylorTail, hA]

private lemma taylorTail_bad (p : Parameters) (i : System) (m n k : ℕ) (N : Node d L)
    (F : Form d L) (B : Finset (Torus d L)) (b s x y : Torus d L)
    (hb : sRMaskBad B b s x y) :
    taylorTail p i m (y+b) s (sRMaskTest N F B n k b s x y) = 0 := by
  have h0 : sRMaskTest N F B n k b s x y = fun _ => 0 := by
    funext σ
    simp [sRMaskTest, hb]
  rw [h0, taylorTail_zero_test]

private lemma taylorTail_good (p : Parameters) (i : System) (m n k : ℕ) (N : Node d L)
    (F : Form d L) (B : Finset (Torus d L)) (b s x y : Torus d L)
    (hb : ¬ sRMaskBad B b s x y) :
    taylorTail p i m (y+b) s (sRMaskTest N F B n k b s x y) =
      taylorTail p i m (y+b) s
        (fun σ => hits n k (shiftPins x B) σ * interaction N F.value x y σ) := by
  have h0 : sRMaskTest N F B n k b s x y =
      fun σ => hits n k (shiftPins x B) σ * interaction N F.value x y σ := by
    funext σ
    simp [sRMaskTest, hb, sRHits]
  rw [h0]

private lemma output_taylor (p : Parameters) (i : System) (m n k : ℕ) (N : Node d L)
    (F : Form d L) (B : Finset (Torus d L)) (b s : Torus d L)
    (hlin : sRLinear p d L i) (hm : 4 ≤ m) (hn : 1 ≤ n) (hs : s ≠ 0)
    (hfirst : ∀ x y, First (n+k) (sRMaskTest N F B n k b s x y)) (y : Torus d L) :
    taylorTail p i m (y+b) s (fun σ => sRMaskOutput N F B n k b s false σ y) =
      ∑ x, taylorTail p i m (y+b) s (sRMaskTest N F B n k b s x y) := by
  have hid : (fun σ => sRMaskOutput N F B n k b s false σ y) =
      fun σ => ∑ x, sRMaskTest N F B n k b s x y σ := by
    funext σ
    simp [sRMaskOutput, sRMaskMove]
  rw [hid]
  unfold sRLinear at hlin
  exact hlin m (n+k) (y+b) s hm (by omega) hs (fun x => sRMaskTest N F B n k b s x y)
    (fun x => hfirst x y)

private lemma mean_swap_sum {V : Type} [Fintype V] (f : V → V → ℝ) :
    mean (fun y => ∑ x, f x y) = mean (fun x => ∑ y, f x y) := by
  simp only [mean]
  rw [Finset.sum_comm]

public theorem SRMaskAverage : Parisi.SRMaskAverageStatement := by
  unfold Parisi.SRMaskAverageStatement
  intro d L p i N F B m n k b s hlin hm hn hs hfirst
  unfold pinTail
  simp only [output_taylor p i m n k N F B b s hlin hm hn hs hfirst]
  rw [mean_swap_sum (fun x y => taylorTail p i m (y+b) s (sRMaskTest N F B n k b s x y))]
  congr 1
  congr 1
  congr 1
  funext x
  apply Finset.sum_congr rfl
  intro y _
  split_ifs with hb
  · rw [taylorTail_bad p i m n k N F B b s x y hb]
  · rw [taylorTail_good p i m n k N F B b s x y hb]

end Parisi.SwapRemainder.Proofs
