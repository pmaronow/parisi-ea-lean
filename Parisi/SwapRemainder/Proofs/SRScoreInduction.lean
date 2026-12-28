module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

public theorem SRScoreInduction : Parisi.SRScoreInductionStatement := by
  unfold Parisi.SRScoreInductionStatement
  intro hpeel d L H n j x s
  induction j with
  | zero =>
    intro w B _ hw hB hprod
    unfold Parisi.sRScoreProducts at hprod
    have h0 := hprod (fun _ => 0) (fun _ => 0) (fun r hr => absurd hr (Nat.not_lt_zero r))
    simpa using h0
  | succ j ih =>
    intro w B hnH hw hB hprod
    unfold Parisi.sRScoreProducts at hprod
    have hnH' : n + 2 * j ≤ H := by omega
    have hP : ∀ z : Parisi.SRTuple d L H,
        0 ≤ ∏ r ∈ Finset.range j, |Parisi.Spatial.score (n + 2 * r) x s (Parisi.sRFill z)| :=
      fun z => Finset.prod_nonneg (fun r _ => abs_nonneg _)

    have hpair : ∀ a a' : ℕ, a < a' → a' < H →
        (∑ z, (w z * ∏ r ∈ Finset.range j, |Parisi.Spatial.score (n + 2 * r) x s (Parisi.sRFill z)|)
            * |Parisi.Spatial.row s a a' (Parisi.sRFill z) x|) ≤ (6 * (H:ℝ)^2)^j * B := by
      intro a a' hlt hH
      have hIH : Parisi.sRScoreProducts H j x s
          (fun z => w z * |Parisi.Spatial.row s a a' (Parisi.sRFill z) x|) B := by
        unfold Parisi.sRScoreProducts
        intro a₁ a₂ hr
        have hvalid : ∀ r < j + 1,
            Function.update a₁ j a r < Function.update a₂ j a' r ∧
              Function.update a₂ j a' r < H := by
          intro r hr'
          by_cases hrj : r < j
          · rw [Function.update_of_ne (Nat.ne_of_lt hrj), Function.update_of_ne (Nat.ne_of_lt hrj)]
            exact hr r hrj
          · have hreq : r = j := by omega
            rw [hreq, Function.update_self, Function.update_self]
            exact ⟨hlt, hH⟩
        have hrow : ∀ z : Parisi.SRTuple d L H,
            ∏ r ∈ Finset.range (j + 1),
                |Parisi.Spatial.row s (Function.update a₁ j a r) (Function.update a₂ j a' r)
                  (Parisi.sRFill z) x|
              = (∏ r ∈ Finset.range j, |Parisi.Spatial.row s (a₁ r) (a₂ r) (Parisi.sRFill z) x|)
                * |Parisi.Spatial.row s a a' (Parisi.sRFill z) x| := by
          intro z
          rw [Finset.prod_range_succ, Function.update_self, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl (fun r hr'' => ?_)
          have hne : r ≠ j := Nat.ne_of_lt (Finset.mem_range.mp hr'')
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
        calc ∑ z, (w z * |Parisi.Spatial.row s a a' (Parisi.sRFill z) x|)
                * ∏ r ∈ Finset.range j, |Parisi.Spatial.row s (a₁ r) (a₂ r) (Parisi.sRFill z) x|
            = ∑ z, w z * ∏ r ∈ Finset.range (j + 1),
                |Parisi.Spatial.row s (Function.update a₁ j a r) (Function.update a₂ j a' r)
                  (Parisi.sRFill z) x| := by
              refine Finset.sum_congr rfl (fun z _ => ?_)
              rw [hrow z]
              ring
          _ ≤ B := hprod (Function.update a₁ j a) (Function.update a₂ j a') hvalid
      have e : ∑ z, (w z * ∏ r ∈ Finset.range j, |Parisi.Spatial.score (n + 2 * r) x s (Parisi.sRFill z)|)
            * |Parisi.Spatial.row s a a' (Parisi.sRFill z) x|
          = ∑ z, (w z * |Parisi.Spatial.row s a a' (Parisi.sRFill z) x|)
            * ∏ r ∈ Finset.range j, |Parisi.Spatial.score (n + 2 * r) x s (Parisi.sRFill z)| :=
        Finset.sum_congr rfl (fun z _ => by ring)
      rw [e]
      exact ih (fun z => w z * |Parisi.Spatial.row s a a' (Parisi.sRFill z) x|) B hnH'
        (fun z => mul_nonneg (hw z) (abs_nonneg _)) hB hIH

    have hfinal := hpeel d L H (n + 2 * j) x s
      (fun z => w z * ∏ r ∈ Finset.range j, |Parisi.Spatial.score (n + 2 * r) x s (Parisi.sRFill z)|)
      ((6 * (H:ℝ)^2)^j * B) (by omega)
      (fun z => mul_nonneg (hw z) (hP z))
      (mul_nonneg (pow_nonneg (by positivity) j) hB) hpair
    have hsplit : ∑ z, w z * ∏ r ∈ Finset.range (j + 1),
          |Parisi.Spatial.score (n + 2 * r) x s (Parisi.sRFill z)|
        = ∑ z, (w z * ∏ r ∈ Finset.range j, |Parisi.Spatial.score (n + 2 * r) x s (Parisi.sRFill z)|)
            * |Parisi.Spatial.score (n + 2 * j) x s (Parisi.sRFill z)| :=
      Finset.sum_congr rfl (fun z _ => by rw [Finset.prod_range_succ]; ring)
    rw [hsplit]
    calc _ ≤ 6 * (H:ℝ)^2 * ((6 * (H:ℝ)^2)^j * B) := hfinal
      _ = (6 * (H:ℝ)^2)^(j + 1) * B := by ring

end Parisi.SwapRemainder.Proofs
