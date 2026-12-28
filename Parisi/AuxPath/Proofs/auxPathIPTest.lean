module
public import Parisi.AuxPath.Statements.IPKernel

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath.IP

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem meas_pathAt (k : ℕ) (x : Parisi.Torus d L) :
    Measurable (fun z : Parisi.Spatial.Path d L => Parisi.Spatial.pathAt z k x) := by
  show Measurable (fun z : Parisi.Spatial.Path d L =>
    Real.sqrt (Parisi.Spatial.delta d) *
      ∑ i : Fin (Parisi.Spatial.depth d), if i.val < k then z i x else 0)
  refine measurable_const.mul (Finset.measurable_sum _ (fun i _ => ?_))
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply x).comp (measurable_pi_apply i)
  · simp only [h, ↓reduceIte]
    exact measurable_const

private theorem meas_twist (s : ℝ) (σ : Parisi.Spin (Parisi.Torus d L)) :
    Measurable (fun z : Parisi.Spatial.Path d L =>
      Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.pathAt z (Parisi.Spatial.depth d)) σ) := by
  show Measurable (fun z : Parisi.Spatial.Path d L =>
    ∑ x, s * Parisi.Spatial.pathAt z (Parisi.Spatial.depth d) x * Parisi.sign (σ x))
  exact Finset.measurable_sum _ (fun x _ =>
    (measurable_const.mul (meas_pathAt (Parisi.Spatial.depth d) x)).mul measurable_const)

private theorem meas_field (H : Energy d L) (s : ℝ) (σ : Parisi.Spin (Parisi.Torus d L)) :
    Measurable (fun z : Parisi.Spatial.Path d L => fieldEnergy H s z σ) := by
  show Measurable (fun z : Parisi.Spatial.Path d L =>
    H σ + Parisi.Spatial.twist (fun _ => s) (Parisi.Spatial.pathAt z (Parisi.Spatial.depth d)) σ)
  exact measurable_const.add (meas_twist s σ)

private theorem meas_slice (F : TestFn d L)
    (hFm : Measurable (fun w : Parisi.Spatial.Path d L × Parisi.Spin (Parisi.Torus d L) =>
      F w.1 w.2)) (σ : Parisi.Spin (Parisi.Torus d L)) :
    Measurable (fun z : Parisi.Spatial.Path d L => F z σ) :=
  hFm.comp (measurable_id.prodMk measurable_const)

private theorem meas_base (H : Energy d L) (s : ℝ) : Measurable (base H s) := by
  show Measurable (fun z : Parisi.Spatial.Path d L =>
    ∑ σ, Real.exp (fieldEnergy H s z σ))
  exact Finset.measurable_sum _ (fun σ _ =>
    Real.continuous_exp.measurable.comp (meas_field H s σ))

private theorem pos_base (H : Energy d L) (s : ℝ) (z : Parisi.Spatial.Path d L) :
    0 < base H s z := by
  show 0 < ∑ σ, Real.exp (fieldEnergy H s z σ)
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem meas_signedSum (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hFm : Measurable (fun w : Parisi.Spatial.Path d L × Parisi.Spin (Parisi.Torus d L) =>
      F w.1 w.2)) :
    Measurable (signedSum H s F) := by
  show Measurable (fun z : Parisi.Spatial.Path d L =>
    ∑ σ, Real.exp (fieldEnergy H s z σ) * F z σ)
  exact Finset.measurable_sum _ (fun σ _ =>
    (Real.continuous_exp.measurable.comp (meas_field H s σ)).mul (meas_slice F hFm σ))

private theorem meas_shifted (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hFm : Measurable (fun w : Parisi.Spatial.Path d L × Parisi.Spin (Parisi.Torus d L) =>
      F w.1 w.2)) (t : ℝ) :
    Measurable (shifted H s F t) := by
  show Measurable (fun z : Parisi.Spatial.Path d L =>
    ∑ σ, Real.exp (fieldEnergy H s z σ + t * F z σ))
  exact Finset.measurable_sum _ (fun σ _ =>
    Real.continuous_exp.measurable.comp
      ((meas_field H s σ).add (measurable_const.mul (meas_slice F hFm σ))))

private theorem meas_terminal (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hFm : Measurable (fun w : Parisi.Spatial.Path d L × Parisi.Spin (Parisi.Torus d L) =>
      F w.1 w.2)) :
    Measurable (terminalTest H s F) := by
  show Measurable (fun z : Parisi.Spatial.Path d L => signedSum H s F z / base H s z)
  exact (meas_signedSum H s F hFm).div (meas_base H s)

private theorem abs_signedSum_le (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hFb : ∀ z σ, |F z σ| ≤ 1) (z : Parisi.Spatial.Path d L) :
    |signedSum H s F z| ≤ base H s z := by
  show |∑ σ, Real.exp (fieldEnergy H s z σ) * F z σ|
      ≤ ∑ σ, Real.exp (fieldEnergy H s z σ)
  calc |∑ σ, Real.exp (fieldEnergy H s z σ) * F z σ|
      ≤ ∑ σ, |Real.exp (fieldEnergy H s z σ) * F z σ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, Real.exp (fieldEnergy H s z σ) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hFb z σ)

private theorem abs_terminal_le (H : Energy d L) (s : ℝ) (F : TestFn d L)
    (hFb : ∀ z σ, |F z σ| ≤ 1) (z : Parisi.Spatial.Path d L) :
    |terminalTest H s F z| ≤ 1 := by
  have hb : 0 < base H s z := pos_base H s z
  have hs : |signedSum H s F z| ≤ base H s z := abs_signedSum_le H s F hFb z
  unfold terminalTest
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb, one_mul]
  exact hs

public theorem auxPathIPTest : Parisi.auxPathIPTestStatement := by
  unfold Parisi.auxPathIPTestStatement
  intro d L H s F hF
  obtain ⟨hFm, hFb⟩ := hF
  exact ⟨meas_base H s, fun z => pos_base H s z, meas_signedSum H s F hFm,
    meas_terminal H s F hFm, fun z => abs_terminal_le H s F hFb z,
    fun t => meas_shifted H s F hFm t⟩

end Parisi.AuxPath.Proofs
