module
public import Parisi.AuxKernel.Statements.Kernel

namespace Parisi.AuxKernel.Proofs

private lemma kappa_pos (d : Parisi.Dim) : 0 < Parisi.Spatial.kappa d :=
  Real.exp_pos _

private lemma inv_kappa_pos (d : Parisi.Dim) : 0 < (Parisi.Spatial.kappa d)⁻¹ :=
  inv_pos.mpr (kappa_pos d)

private lemma levels_eq_ceil (d : Parisi.Dim) :
    Parisi.Spatial.levels d = ⌈(Parisi.Spatial.kappa d)⁻¹⌉₊ := by
  have h : 0 < ⌈(Parisi.Spatial.kappa d)⁻¹⌉₊ := Nat.ceil_pos.mpr (inv_kappa_pos d)
  unfold Parisi.Spatial.levels Parisi.Spatial.depth
  omega

private lemma levels_pos (d : Parisi.Dim) : 0 < Parisi.Spatial.levels d := by
  rw [levels_eq_ceil]
  exact Nat.ceil_pos.mpr (inv_kappa_pos d)

private lemma depth_lt_levels (d : Parisi.Dim) :
    Parisi.Spatial.depth d < Parisi.Spatial.levels d :=
  Nat.lt_succ_self (Parisi.Spatial.depth d)

private lemma delta_pos (d : Parisi.Dim) : 0 < Parisi.Spatial.delta d := by
  unfold Parisi.Spatial.delta
  apply div_pos (kappa_pos d)
  exact_mod_cast levels_pos d

private lemma exponent_valid (d : Parisi.Dim) :
    Parisi.Cascade.ValidLevels (Parisi.Spatial.exponent d) := by
  have hL : (0 : ℝ) < (Parisi.Spatial.levels d : ℝ) := by
    exact_mod_cast levels_pos d
  have hLt : ∀ i : Fin (Parisi.Spatial.depth d),
      (i.val : ℝ) + 1 < (Parisi.Spatial.levels d : ℝ) := by
    intro i
    have hi : i.val < Parisi.Spatial.depth d := i.isLt
    have hdl := depth_lt_levels d
    have h1 : i.val + 1 < Parisi.Spatial.levels d := by omega
    have h2 : ((i.val + 1 : ℕ) : ℝ) < (Parisi.Spatial.levels d : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hv : i.val < j.val := hij
    have hr : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hv
    unfold Parisi.Spatial.exponent
    have h : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by linarith
    exact div_lt_div_of_pos_right h hL
  · intro i
    unfold Parisi.Spatial.exponent
    constructor
    · apply div_pos _ hL
      positivity
    · rw [div_lt_one hL]
      exact hLt i

private lemma depth_bound (d : Parisi.Dim) :
    (Parisi.Spatial.depth d : ℝ) * Parisi.Spatial.delta d < Parisi.Spatial.kappa d := by
  have hK := kappa_pos d
  have hL : (0 : ℝ) < (Parisi.Spatial.levels d : ℝ) := by
    exact_mod_cast levels_pos d
  have hDL : (Parisi.Spatial.depth d : ℝ) < (Parisi.Spatial.levels d : ℝ) := by
    exact_mod_cast depth_lt_levels d
  have hratio : (Parisi.Spatial.depth d : ℝ) / (Parisi.Spatial.levels d : ℝ) < 1 :=
    (div_lt_one hL).mpr hDL
  have h1 := mul_lt_mul_of_pos_left hratio hK
  unfold Parisi.Spatial.delta
  have heq : (Parisi.Spatial.depth d : ℝ) * (Parisi.Spatial.kappa d / (Parisi.Spatial.levels d : ℝ))
      = Parisi.Spatial.kappa d * ((Parisi.Spatial.depth d : ℝ) / (Parisi.Spatial.levels d : ℝ)) := by
    ring
  rw [heq]
  linarith

public theorem AKGrid : Parisi.AKGridStatement := by
  unfold Parisi.AKGridStatement
  intro d
  exact ⟨levels_eq_ceil d, delta_pos d, exponent_valid d, depth_bound d⟩

end Parisi.AuxKernel.Proofs
