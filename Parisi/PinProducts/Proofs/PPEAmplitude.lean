module
public import Parisi.PinProducts.Statements.Active

open scoped Classical

namespace Parisi.PinProducts.Proofs

theorem torusDist_comm_ppe {d : Dim} {L : Side} (x y : Torus d L) :
    torusDist y x = torusDist x y := by
  unfold torusDist
  exact Finset.sum_congr rfl fun i _ => min_comm _ _

theorem torusK_symm_ppe {d : Dim} {L : Side} (x y : Torus d L) :
    torusK d L y x = torusK d L x y := by
  simp only [torusK]
  rw [torusDist_comm_ppe]

theorem edgeEntry_torusK_ppe {d : Dim} {L : Side} (e : Edge (Torus d L))
    (x y : Torus d L) (h : e.val = s(x, y)) :
    edgeEntry (torusK d L) e = torusK d L x y := by
  rw [edgeEntry, h]
  show (torusK d L x y + torusK d L y x) / 2 = torusK d L x y
  rw [torusK_symm_ppe x y]
  ring

theorem torusK_eq_inv_ppe {d : Dim} {L : Side} {x y : Torus d L}
    (hpos : 0 < torusK d L x y) : torusK d L x y = (2 * (d.val : ℝ))⁻¹ := by
  simp only [torusK] at hpos ⊢
  by_cases h : torusDist x y = 1
  · simp [h]
  · simp [h] at hpos

public theorem PPEAmplitude : Parisi.PPEAmplitudeStatement := by
  intro p d L B c hc
  rw [Parisi.Spatial.incident, Finset.mem_filter] at hc
  obtain ⟨-, hP⟩ := hc
  cases c with
  | inl v => exact False.elim hP
  | inr e =>
    obtain ⟨hpos, x, -, hx⟩ := hP
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
    rw [edgeEntry_torusK_ppe e x y hy] at hpos
    have hK := torusK_eq_inv_ppe hpos
    simp only [Parisi.amplitudes, Sum.elim_inr]
    rw [edgeEntry_torusK_ppe e x y hy, hK]
    rw [show Parisi.PP.v p d = p.t * (2 * (d.val : ℝ))⁻¹ from by
      unfold Parisi.PP.v
      ring]

end Parisi.PinProducts.Proofs
