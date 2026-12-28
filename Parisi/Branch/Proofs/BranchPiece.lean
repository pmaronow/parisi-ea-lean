module
public import Parisi.Branch.Statements.Flip

namespace Parisi.Branch.Proofs

private theorem measurable_split_gen {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (F : α → γ → ℝ → ℂ) (hF : Measurable (fun w : (α × γ) × ℝ => F w.1.1 w.1.2 w.2))
    (k : ℝ → ℝ) (hk : Measurable k) :
    Measurable (fun v : α × γ × ℝ => (k v.2.2 : ℂ) * F v.1 v.2.1 (Real.exp (-2 * v.2.2))) := by
  have hkv : Measurable (fun v : α × γ × ℝ => (k v.2.2 : ℂ)) :=
    Complex.measurable_ofReal.comp (hk.comp (measurable_snd.comp measurable_snd))
  have hexp : Measurable (fun v : α × γ × ℝ => Real.exp (-2 * v.2.2)) := by
    fun_prop
  have hpair : Measurable (fun v : α × γ × ℝ =>
      ((v.1, v.2.1), Real.exp (-2 * v.2.2))) :=
    Measurable.prodMk (Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd)) hexp
  have hq : Measurable (fun v : α × γ × ℝ => F v.1 v.2.1 (Real.exp (-2 * v.2.2))) :=
    hF.comp hpair
  exact hkv.mul hq

private theorem splitTest_norm_le {n : ℕ} (x : Site n) (k : ℝ → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hkb : ∀ h, |k h| ≤ R)
    (hQb : ∀ a g s, 0 ≤ s → ‖x.Q a g s‖ ≤ x.d.B) (v : x.A × x.G × ℝ) :
    ‖x.splitTest k v‖ ≤ R * x.d.B := by
  unfold Site.splitTest
  have hs : 0 ≤ Real.exp (-2 * v.2.2) := (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hkb v.2.2) (hQb v.1 v.2.1 _ hs) (norm_nonneg _) hR

public theorem BranchPiece : Parisi.BranchPieceStatement := by
  intro n x hx k R hb
  obtain ⟨hR, hk, hkb⟩ := hb
  obtain ⟨hQ, _, hB⟩ := hx
  refine ⟨?_, fun z => splitTest_norm_le x k R hR hkb hB z⟩
  unfold Site.splitTest
  exact measurable_split_gen x.Q hQ k hk

end Parisi.Branch.Proofs
