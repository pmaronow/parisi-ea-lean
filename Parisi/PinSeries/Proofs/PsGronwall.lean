module
public import Parisi.PinSeries.Statements.Heat

namespace Parisi.PinSeries.Proofs

open Set

private lemma hasDerivWithinAt_expMul {f g : ℝ → ℝ} {k s : ℝ}
    (hf : HasDerivWithinAt f (g s) (Icc (0:ℝ) 1) s) :
    HasDerivWithinAt (fun t => Real.exp (k * t) * f t)
      (Real.exp (k * s) * (k * f s + g s)) (Icc (0:ℝ) 1) s := by
  have he : HasDerivAt (fun t => Real.exp (k * t)) (Real.exp (k * s) * (k * 1)) s :=
    ((hasDerivAt_id' s).const_mul k).exp
  have hm := he.hasDerivWithinAt.mul hf
  convert hm using 1
  ring

private lemma expMul_antitone {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g s) (Icc (0:ℝ) 1) s)
    (hg : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ c * f s) :
    AntitoneOn (fun t => Real.exp (-c * t) * f t) (Icc (0:ℝ) 1) := by
  have hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => Real.exp (-c * t) * f t)
      (Real.exp (-c * s) * (-c * f s + g s)) (Icc (0:ℝ) 1) s :=
    fun s hs => hasDerivWithinAt_expMul (hf s hs)
  have hcont : ContinuousOn (fun t => Real.exp (-c * t) * f t) (Icc (0:ℝ) 1) :=
    fun s hs => (hd s hs).continuousWithinAt
  have hint : ∀ s ∈ interior (Icc (0:ℝ) 1),
      HasDerivWithinAt (fun t => Real.exp (-c * t) * f t)
        (Real.exp (-c * s) * (-c * f s + g s)) (interior (Icc (0:ℝ) 1)) s := by
    intro s hs
    rw [interior_Icc] at hs ⊢
    exact ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hnn : ∀ s ∈ interior (Icc (0:ℝ) 1),
      Real.exp (-c * s) * (-c * f s + g s) ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hs' : s ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hs
    have hb := hg s hs'
    have hle := le_abs_self (g s)
    have hX : -c * f s + g s ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hX
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) 1) hcont hint hnn

private lemma expMul_monotone {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g s) (Icc (0:ℝ) 1) s)
    (hg : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ c * f s) :
    MonotoneOn (fun t => Real.exp (c * t) * f t) (Icc (0:ℝ) 1) := by
  have hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t => Real.exp (c * t) * f t)
      (Real.exp (c * s) * (c * f s + g s)) (Icc (0:ℝ) 1) s :=
    fun s hs => hasDerivWithinAt_expMul (hf s hs)
  have hcont : ContinuousOn (fun t => Real.exp (c * t) * f t) (Icc (0:ℝ) 1) :=
    fun s hs => (hd s hs).continuousWithinAt
  have hint : ∀ s ∈ interior (Icc (0:ℝ) 1),
      HasDerivWithinAt (fun t => Real.exp (c * t) * f t)
        (Real.exp (c * s) * (c * f s + g s)) (interior (Icc (0:ℝ) 1)) s := by
    intro s hs
    rw [interior_Icc] at hs ⊢
    exact ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hnn : ∀ s ∈ interior (Icc (0:ℝ) 1),
      0 ≤ Real.exp (c * s) * (c * f s + g s) := by
    intro s hs
    rw [interior_Icc] at hs
    have hs' : s ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hs
    have hb := hg s hs'
    have hle := neg_abs_le (g s)
    have hX : 0 ≤ c * f s + g s := by linarith
    exact mul_nonneg (Real.exp_pos _).le hX
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1) hcont hint hnn

public theorem PsGronwall : Parisi.PsGronwallStatement := by
  unfold Parisi.PsGronwallStatement
  intro f g c hf hg
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hanti := expMul_antitone hf hg
  have hmono := expMul_monotone hf hg
  have hA : Real.exp (-c * 1) * f 1 ≤ Real.exp (-c * 0) * f 0 :=
    hanti h0 h1 zero_le_one
  have hB : Real.exp (c * 0) * f 0 ≤ Real.exp (c * 1) * f 1 :=
    hmono h0 h1 zero_le_one
  simp only [mul_one, mul_zero, Real.exp_zero, one_mul] at hA hB
  have hec : Real.exp c * Real.exp (-c) = 1 := by
    rw [← Real.exp_add]
    simp
  constructor
  · calc f 1 = Real.exp c * (Real.exp (-c) * f 1) := by
          rw [← mul_assoc, hec, one_mul]
      _ ≤ Real.exp c * f 0 := mul_le_mul_of_nonneg_left hA (Real.exp_pos c).le
  · exact hB

end Parisi.PinSeries.Proofs
