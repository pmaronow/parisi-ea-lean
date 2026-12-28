module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

open Filter Topology

private theorem torusSqrtTail_eq_zero_of_support {d n R : ℕ} (K : SpinGlass.Torus d n → ℝ)
    (hR : 1 ≤ R) (hK : ∀ z, K z ≠ 0 → SpinGlass.residueSize z ≤ 1) :
    SpinGlass.torusSqrtTail K R = 0 := by
  unfold SpinGlass.torusSqrtTail
  refine Finset.sum_eq_zero (fun z _ => ?_)
  by_cases hz : K z = 0
  · simp [hz]
  · have hle := hK z hz
    have hnot : ¬ R < SpinGlass.residueSize z := by omega
    simp [hnot]

private theorem gsKs_ne_zero_residueSize (d : Dim) (n : ℕ)
    (hS : ∀ a : Axis d × Bool,
      SpinGlass.residueSize (gsSigned (gsTorusStep d n) a) ≤ 1)
    (z : SpinGlass.Torus d.val n) (hz : gsKs d n z ≠ 0) :
    SpinGlass.residueSize z ≤ 1 := by
  unfold gsKs gsK at hz
  split_ifs at hz with hmem
  · obtain ⟨a, rfl⟩ := hmem
    exact hS a
  · exact absurd rfl hz

public theorem GSTail : Parisi.GSTailStatement := by
  unfold Parisi.GSTailStatement
  intro hShort d

  have hzero : ∀ R : ℕ, 1 ≤ R →
      ∀ᶠ n : ℕ in atTop, SpinGlass.torusSqrtTail (gsKs d n) R = 0 := by
    intro R hR
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact torusSqrtTail_eq_zero_of_support (gsKs d n) hR
      (fun z hz => gsKs_ne_zero_residueSize d n (fun a => ((hShort d a).2 n hn).2) z hz)

  have hlim : ∀ᶠ R : ℕ in atTop,
      Filter.limsup (fun n => SpinGlass.torusSqrtTail (gsKs d n) R) atTop = 0 := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [Filter.limsup_congr (hzero R hR)]
    exact Filter.limsup_const (0 : ENNReal)
  exact tendsto_const_nhds.congr' (hlim.mono fun R hR => hR.symm)

end Parisi.GibbsSpecification.Proofs
