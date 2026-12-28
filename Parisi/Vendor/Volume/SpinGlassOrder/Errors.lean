-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace SpinGlass

open Filter
open scoped Topology

noncomputable section

def bondSecantError (t C b h : ℝ) : ℝ :=
  h / t + 4 * (1 + (4 : ℝ) ^ (1 / 3 : ℝ)) * C * b ^ (1 / 3 : ℝ) / h

def fieldSecantError (γ C b h : ℝ) : ℝ :=
  h / γ + 4 * C * b ^ (1 / 3 : ℝ) / h

def feasibleErrors (cap : ℝ) (error : ℝ → ℝ) : Set ℝ := error '' Set.Ioc 0 cap

theorem feasibleErrors_nonempty {cap : ℝ} (hcap : 0 < cap) (error : ℝ → ℝ) :
    (feasibleErrors cap error).Nonempty :=
  ⟨error cap, cap, ⟨hcap, le_rfl⟩, rfl⟩

theorem feasibleErrors_bddBelow {cap : ℝ} {error : ℝ → ℝ}
    (h : ∀ width ∈ Set.Ioc 0 cap, 0 ≤ error width) :
    BddBelow (feasibleErrors cap error) :=
  ⟨0, fun _ ⟨width, hw, heq⟩ => heq ▸ h width hw⟩

def bondErrorInf (t C b τ tail : ℝ) : ℝ :=
  sInf (feasibleErrors (t * τ / 2) (bondSecantError t C b)) + tail

def fieldErrorInf (γ C b : ℝ) : ℝ :=
  sInf (feasibleErrors (γ / 2) (fieldSecantError γ C b))

theorem bondErrorInf_le {t C b τ tail width : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hw : 0 < width) (hcap : width ≤ t * τ / 2) :
    bondErrorInf t C b τ tail ≤ bondSecantError t C b width + tail := by
  apply add_le_add_left
  apply csInf_le (feasibleErrors_bddBelow ?_) ⟨width, ⟨hw, hcap⟩, rfl⟩
  intro h hh
  have hpos := hh.1
  unfold bondSecantError
  positivity

theorem fieldErrorInf_le {γ C b width : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hw : 0 < width) (hcap : width ≤ γ / 2) :
    fieldErrorInf γ C b ≤ fieldSecantError γ C b width := by
  apply csInf_le (feasibleErrors_bddBelow ?_) ⟨width, ⟨hw, hcap⟩, rfl⟩
  intro h hh
  have hpos := hh.1
  unfold fieldSecantError
  positivity

theorem fixedWidth_eventually_small {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {s cap ε : ℝ} (hs : 0 < s) (hcap : 0 < cap) (hε : 0 < ε) (C : ℝ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ cap ∧
      ∀ᶠ i in atTop, h / s + C * b i ^ (1 / 3 : ℝ) / h < ε := by
  let h := min cap (s * ε / 2)
  have hh : 0 < h := lt_min hcap (by positivity)
  have hlt : h / s < ε := (div_lt_iff₀ hs).mpr <| calc
    h ≤ s * ε / 2 := min_le_right _ _
    _ < ε * s := by nlinarith [mul_pos hs hε]
  have hp : Tendsto (fun i => b i ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hb
  have herr : Tendsto (fun i => h / s + C * b i ^ (1 / 3 : ℝ) / h) atTop (𝓝 (h / s)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hp).div_const h)
  exact ⟨h, hh, min_le_left _ _, herr.eventually_lt_const hlt⟩

def retainedWidth (s c b : ℝ) : ℝ := s * min c (b ^ (1 / 6 : ℝ))

theorem retainedWidth_feasible {s c b : ℝ} (hs : 0 < s) (hc : 0 < c) (hb : 0 < b) :
    0 < retainedWidth s c b ∧ retainedWidth s c b ≤ s * c :=
  ⟨mul_pos hs (lt_min hc (Real.rpow_pos_of_pos hb _)),
    mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le⟩

theorem retainedWidth_error_tendsto {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hbpos : ∀ᶠ i in atTop, 0 < b i) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun i => retainedWidth s c (b i) / s +
      C * b i ^ (1 / 3 : ℝ) / retainedWidth s c (b i)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun i => b i ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 6) (Or.inr (by norm_num))).tendsto.comp hb
  have hlim : Tendsto (fun i => b i ^ (1 / 6 : ℝ) + C * b i ^ (1 / 6 : ℝ) / s)
      atTop (𝓝 0) := by
    simpa using hpow.add ((tendsto_const_nhds.mul hpow).div_const s)
  apply hlim.congr'
  filter_upwards [hbpos, hpow.eventually_lt_const hc] with i hbi hsmall
  have hp : 0 < b i ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hbi _
  have hid : b i ^ (1 / 3 : ℝ) = b i ^ (1 / 6 : ℝ) * b i ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hbi]
    norm_num
  rw [retainedWidth, min_eq_right hsmall.le, hid]
  field_simp [hs.ne', hp.ne']

end
end SpinGlass
