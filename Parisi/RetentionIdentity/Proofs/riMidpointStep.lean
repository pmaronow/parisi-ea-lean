module
public import Parisi.RetentionIdentity.Statements.Scale

namespace Parisi.RetentionIdentity.Proofs

open Parisi Parisi.Local Set

private theorem rate_eq {V : Type} [Fintype V] [DecidableEq V] (h : V → ℝ) (v : Edge V → ℝ) :
    varianceRate h (fun _ => 0) (fun e => 2 * v e) (1 / 2) = riRate h v := by
  unfold varianceRate riRate
  refine Finset.sum_congr rfl fun e _ => ?_
  have hint : (fun j : Edge V => (1 - (1 / 2 : ℝ)) * (0 : ℝ) + (1 / 2 : ℝ) * (2 * v j)) = v := by
    funext j
    ring
  show (2 * v e - 0) / 2 * (1 - edgeMoment h
      (fun j : Edge V => (1 - (1 / 2 : ℝ)) * (0 : ℝ) + (1 / 2 : ℝ) * (2 * v j)) e) =
      v e * (1 - edgeMoment h v e)
  rw [hint]
  ring

public theorem riMidpointStep : Parisi.riMidpointStepStatement := by
  unfold Parisi.riMidpointStepStatement Parisi.riMidpointStatement
  intro hC V _ _ h v hh hv
  obtain ⟨_, _, hpath⟩ := hC V h hh
  have hs : ∀ e : Edge V, 0 ≤ (fun _ : Edge V => (0 : ℝ)) e := fun _ => le_refl (0 : ℝ)
  have hw : ∀ e : Edge V, 0 ≤ (fun e : Edge V => 2 * v e) e := fun e => by
    show 0 ≤ 2 * v e
    linarith [hv e]
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnhds : Icc (0 : ℝ) 1 ∈ nhds (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hd := ((hpath (fun _ : Edge V => (0 : ℝ)) (fun e : Edge V => 2 * v e) hs hw).2
    (1 / 2) hmem).hasDerivAt hnhds
  have hF : (fun u : ℝ => free h (fun e : Edge V => u * (2 * v e))) =
      (fun r : ℝ => free h
        (fun j : Edge V => (1 - r) * (fun _ : Edge V => (0 : ℝ)) j +
          r * (fun e : Edge V => 2 * v e) j)) := by
    funext r
    congr 1
    funext j
    show r * (2 * v j) = (1 - r) * 0 + r * (2 * v j)
    ring
  rw [hF, ← rate_eq h v]
  exact hd

end Parisi.RetentionIdentity.Proofs
