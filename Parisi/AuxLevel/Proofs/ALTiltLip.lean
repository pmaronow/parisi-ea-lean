module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open MeasureTheory

private theorem backward_succ_eq (d : Dim) (L : Side) (H : Parisi.ALTable d L) (n : ℕ)
    (x : Parisi.Spatial.Vec d L) :
    Parisi.Spatial.backward H 1 (n+1) x =
      Parisi.alNext (Parisi.alTiltParam d n) (Parisi.Spatial.backward H 1 n) x := by
  rw [Parisi.Spatial.backward.eq_2]
  simp only [Parisi.alNext, Parisi.alZ, Parisi.alW, Parisi.alTiltParam, one_mul]
  rfl

private theorem one_sided (d : Dim) (L : Side) (n : ℕ) (a : ℝ) (ha : 0 < a)
    (hLip : Parisi.alLip n d L)
    (hfin : ∀ H : Parisi.ALTable d L, Parisi.alFinite a (Parisi.Spatial.backward H 1 n))
    (H G : Parisi.ALTable d L) (x x' : Parisi.Spatial.Vec d L) :
    Parisi.alNext a (Parisi.Spatial.backward H 1 n) x ≤
      ‖H - G‖ + Parisi.alN d L * ‖x - x'‖ + Parisi.alNext a (Parisi.Spatial.backward G 1 n) x' := by
  have hLip' := hLip
  unfold Parisi.alLip at hLip'

  have hpt : ∀ y,
      Parisi.alW a (Parisi.Spatial.backward H 1 n) x y ≤
        Real.exp (a * (‖H - G‖ + Parisi.alN d L * ‖x - x'‖)) *
          Parisi.alW a (Parisi.Spatial.backward G 1 n) x' y := by
    intro y
    have hu : Parisi.alStep x y - Parisi.alStep x' y = x - x' := by
      funext i
      simp only [Parisi.alStep, Pi.sub_apply]
      ring
    have h1 := hLip' H G (Parisi.alStep x y) (Parisi.alStep x' y)
    rw [hu] at h1
    have h2 : Parisi.Spatial.backward H 1 n (Parisi.alStep x y) ≤
        (‖H - G‖ + Parisi.alN d L * ‖x - x'‖) +
          Parisi.Spatial.backward G 1 n (Parisi.alStep x' y) := by
      have := (abs_le.mp h1).2
      linarith
    show Real.exp (a * Parisi.Spatial.backward H 1 n (Parisi.alStep x y)) ≤
      Real.exp (a * (‖H - G‖ + Parisi.alN d L * ‖x - x'‖)) *
        Real.exp (a * Parisi.Spatial.backward G 1 n (Parisi.alStep x' y))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc a * Parisi.Spatial.backward H 1 n (Parisi.alStep x y)
        ≤ a * ((‖H - G‖ + Parisi.alN d L * ‖x - x'‖) +
            Parisi.Spatial.backward G 1 n (Parisi.alStep x' y)) :=
          mul_le_mul_of_nonneg_left h2 ha.le
      _ = a * (‖H - G‖ + Parisi.alN d L * ‖x - x'‖) +
            a * Parisi.Spatial.backward G 1 n (Parisi.alStep x' y) := by ring

  have hint1 := (hfin H x).1
  have hint2 := ((hfin G x').1).const_mul (Real.exp (a * (‖H - G‖ + Parisi.alN d L * ‖x - x'‖)))
  have hZ : Parisi.alZ a (Parisi.Spatial.backward H 1 n) x ≤
      Real.exp (a * (‖H - G‖ + Parisi.alN d L * ‖x - x'‖)) *
        Parisi.alZ a (Parisi.Spatial.backward G 1 n) x' := by
    have hm := integral_mono hint1 hint2 (fun y => hpt y)
    rw [integral_const_mul] at hm
    exact hm
  have hZf : 0 < Parisi.alZ a (Parisi.Spatial.backward H 1 n) x := (hfin H x).2
  have hZg : 0 < Parisi.alZ a (Parisi.Spatial.backward G 1 n) x' := (hfin G x').2
  have hlog : Real.log (Parisi.alZ a (Parisi.Spatial.backward H 1 n) x) ≤
      a * (‖H - G‖ + Parisi.alN d L * ‖x - x'‖) +
        Real.log (Parisi.alZ a (Parisi.Spatial.backward G 1 n) x') := by
    have h := Real.log_le_log hZf hZ
    rw [Real.log_mul (Real.exp_pos _).ne' hZg.ne', Real.log_exp] at h
    exact h
  unfold Parisi.alNext
  have e : (‖H - G‖ + Parisi.alN d L * ‖x - x'‖) +
      Real.log (Parisi.alZ a (Parisi.Spatial.backward G 1 n) x') / a =
      (a * (‖H - G‖ + Parisi.alN d L * ‖x - x'‖) +
        Real.log (Parisi.alZ a (Parisi.Spatial.backward G 1 n) x')) / a := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right hlog ha.le

public theorem ALTiltLip : Parisi.ALTiltLipStatement := by
  unfold Parisi.ALTiltLipStatement
  intro d L n hLip ha hfin
  unfold Parisi.alLip
  intro H G x y
  rw [backward_succ_eq d L H n x, backward_succ_eq d L G n y, abs_sub_le_iff]
  have h1 := one_sided d L n (Parisi.alTiltParam d n) ha hLip hfin H G x y
  have h2 := one_sided d L n (Parisi.alTiltParam d n) ha hLip hfin G H y x
  rw [norm_sub_rev G H, norm_sub_rev y x] at h2
  constructor <;> linarith

end Parisi.AuxLevel.Proofs
