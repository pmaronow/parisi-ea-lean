module
public import Parisi.OddIteration.Statements.Stage

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

private theorem valid_mono {d : Dim} {L : Side} (F : Form d L) {n n' R R' : ℕ}
    (hn : n ≤ n') (hR : R ≤ R') (h : F.Valid n R) : F.Valid n' R' := by
  unfold Parisi.Spatial.Form.Valid at h ⊢
  intro a ha
  obtain ⟨hu, hA, hc, hr⟩ := h a ha
  refine ⟨hu, ?_, hc, fun x hx => le_trans (hr x hx) hR⟩
  intro σ τ hστ
  exact hA σ τ (fun i hi x hx' => hστ i (lt_of_lt_of_le hi hn) x hx')

private theorem oiRadius_le_succ (m R t : ℕ) :
    oiRadius m R t ≤ oiRadius m R (t+1) := by
  show oiRadius m R t ≤ 8 * oiRadius m R t + 4*m + 3
  omega

private theorem slots_le_succ {d : Dim} {L : Side} (x : OiData d L) (t : ℕ) :
    x.slots t ≤ x.slots (t+1) := by
  show x.n + 4*x.m*t ≤ x.n + 4*x.m*(t+1)
  exact Nat.add_le_add_left (Nat.mul_le_mul (le_refl (4*x.m)) (Nat.le_succ t)) _

public theorem OiLeftNext : Parisi.oiLeftNextStatement := by
  unfold Parisi.oiLeftNextStatement
  intro d L x t F hF
  unfold Parisi.Spatial.Form.Small at hF ⊢
  obtain ⟨hV, hM⟩ := hF
  exact ⟨valid_mono F (slots_le_succ x t) (oiRadius_le_succ x.m x.R t) hV, hM⟩

end Parisi.OddIteration.Proofs
