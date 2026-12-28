module
public import Parisi.AuxPath.Statements.Walk

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private theorem levels_pos_of_lt (d : Dim) (j : ℕ) (hj : j < Parisi.Spatial.depth d) :
    ((j + 1 : ℕ) : ℝ) < (Parisi.Spatial.levels d : ℝ) := by
  have h : j + 1 < Parisi.Spatial.levels d := by
    unfold Parisi.Spatial.levels
    omega
  exact_mod_cast h

private theorem levels_real_pos (d : Dim) (j : ℕ) (hj : j < Parisi.Spatial.depth d) :
    (0 : ℝ) < (Parisi.Spatial.levels d : ℝ) :=
  lt_of_le_of_lt (Nat.cast_nonneg _) (levels_pos_of_lt d j hj)

private theorem m_pos_of_lt (d : Dim) (j : ℕ) (hj : j < Parisi.Spatial.depth d) :
    0 < Parisi.AuxPath.m d (j + 1) := by
  unfold Parisi.AuxPath.m
  exact div_pos (sub_pos.mpr (levels_pos_of_lt d j hj)) (levels_real_pos d j hj)

private theorem m_le_one_of_lt (d : Dim) (j : ℕ) (hj : j < Parisi.Spatial.depth d) :
    Parisi.AuxPath.m d (j + 1) ≤ 1 := by
  unfold Parisi.AuxPath.m
  refine div_le_one_of_le₀ ?_ (le_of_lt (levels_real_pos d j hj))
  have h0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

private theorem continuous_advance {d : Dim} {L : Side} (s : ℝ) (x : Parisi.Spatial.Vec d L) :
    Continuous (fun y : Parisi.Spatial.Vec d L => Parisi.AuxPath.advance s x y) := by
  unfold Parisi.AuxPath.advance
  refine continuous_pi fun a => ?_
  fun_prop

private theorem nextLog_measurable {d : Dim} {L : Side} (H : Parisi.AuxPath.Cube d L → ℝ)
    (s : ℝ) (j : ℕ) (hj : j ≤ Parisi.Spatial.depth d)
    (hA : Parisi.AuxPath.analytic d L) (x : Parisi.Spatial.Vec d L) :
    Measurable (Parisi.AuxPath.nextLog H s j x) := by
  unfold Parisi.AuxPath.analytic at hA
  have hcont : Continuous
      (fun w : (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L =>
        Parisi.Spatial.backward w.1 s j w.2) :=
    (hA.1 s j hj).continuous
  have hc : Continuous
      (fun y : Parisi.Spatial.Vec d L =>
        ((H, Parisi.AuxPath.advance s x y) :
          (Parisi.AuxPath.Cube d L → ℝ) × Parisi.Spatial.Vec d L)) :=
    Continuous.prodMk continuous_const (continuous_advance s x)
  exact (hcont.comp hc).measurable

private theorem nextLog_integrable {d : Dim} {L : Side} (H : Parisi.AuxPath.Cube d L → ℝ)
    (s : ℝ) (j : ℕ) (hj : j < Parisi.Spatial.depth d)
    (hA : Parisi.AuxPath.analytic d L) (x : Parisi.Spatial.Vec d L) :
    Integrable (fun y => Real.exp (Parisi.AuxPath.m d (j + 1) *
      Parisi.AuxPath.nextLog H s j x y)) (Parisi.iid (Parisi.Torus d L)).toMeasure := by
  unfold Parisi.AuxPath.analytic at hA
  exact (hA.2 s j hj H x)

public theorem auxPathStep : Parisi.auxPathStepStatement := by
  intro hnorm d L hA H s j hj x
  have hm0 : 0 < Parisi.AuxPath.m d (j + 1) := m_pos_of_lt d j hj
  have hm1 : Parisi.AuxPath.m d (j + 1) ≤ 1 := m_le_one_of_lt d j hj
  have hreg : Parisi.AuxPath.regular (Parisi.iid (Parisi.Torus d L))
      (Parisi.AuxPath.m d (j + 1)) (Parisi.AuxPath.nextLog H s j x) := by
    unfold Parisi.AuxPath.regular
    exact ⟨nextLog_measurable H s j (le_of_lt hj) hA x,
      nextLog_integrable H s j hj hA x⟩
  have hnl : Parisi.AuxPath.normalized (Parisi.iid (Parisi.Torus d L))
      (Parisi.AuxPath.m d (j + 1)) (Parisi.AuxPath.nextLog H s j x) :=
    hnorm (Parisi.Torus d L → ℝ) (Parisi.iid (Parisi.Torus d L))
      (Parisi.AuxPath.m d (j + 1)) (Parisi.AuxPath.nextLog H s j x) hm0 hreg
  refine ⟨hm0, hm1, hreg, hnl, ?_⟩
  rfl

end Parisi.AuxPath.Proofs
