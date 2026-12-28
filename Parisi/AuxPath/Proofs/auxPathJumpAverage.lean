module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

open MeasureTheory Parisi Parisi.Spatial Parisi.AuxPath

private theorem abs_site_le (d : Dim) (L : Side) (x : Torus d L) :
    ∀ σ : Cube d L, |site x σ| ≤ 1 := by
  intro σ
  unfold site Parisi.sign
  split_ifs <;> norm_num

private theorem sq_sub_le_four {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (a - b) ^ 2 ≤ 4 := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  nlinarith [mul_nonneg (by linarith [h1.1, h1.2] : (0:ℝ) ≤ 1 - a)
      (by linarith [h2.1, h2.2] : (0:ℝ) ≤ 1 - b),
    mul_nonneg (by linarith [h1.1, h1.2] : (0:ℝ) ≤ 1 + a)
      (by linarith [h2.1, h2.2] : (0:ℝ) ≤ 1 + b),
    mul_nonneg (by linarith [h1.1, h1.2] : (0:ℝ) ≤ 1 - a)
      (by linarith [h1.1, h1.2] : (0:ℝ) ≤ 1 + a),
    mul_nonneg (by linarith [h2.1, h2.2] : (0:ℝ) ≤ 1 - b)
      (by linarith [h2.1, h2.2] : (0:ℝ) ≤ 1 + b)]

private noncomputable def sqIncrement (p : Parameters) (d : Dim) (L : Side) (x : Torus d L)
    (k : ℕ) : Noise (Torus d L) → Pay d L (depth d) :=
  fun ω w _ => (prefixMean (profileEnergy p (torusK d L) ω) (site x) (k+1) w
    - prefixMean (profileEnergy p (torusK d L) ω) (site x) k w) ^ 2

private theorem prefix_meas_pair (hJ : auxPathPrefixJointStatement) (p : Parameters)
    (d : Dim) (L : Side) (hctl : controls d L) (x : Torus d L) (j : ℕ) (hj : j ≤ depth d) :
    Measurable (fun q : Noise (Torus d L) × Spatial.Path d L =>
      prefixMean (profileEnergy p (torusK d L) q.1) (site x) j q.2) :=
  (hJ p d L hctl (site x) (abs_site_le d L x) j hj).1

private theorem prefix_abs_le (hJ : auxPathPrefixJointStatement) (p : Parameters)
    (d : Dim) (L : Side) (hctl : controls d L) (x : Torus d L) (j : ℕ) (hj : j ≤ depth d)
    (ω : Noise (Torus d L)) (w : Spatial.Path d L) :
    |prefixMean (profileEnergy p (torusK d L) ω) (site x) j w| ≤ 1 :=
  (hJ p d L hctl (site x) (abs_site_le d L x) j hj).2 ω w

private theorem sqIncrement_le (hJ : auxPathPrefixJointStatement) (p : Parameters)
    (d : Dim) (L : Side) (hctl : controls d L) (x : Torus d L) (k : ℕ) (hk : k < depth d)
    (ω : Noise (Torus d L)) (w : Spatial.Path d L) (σ : Cube d L) :
    |sqIncrement p d L x k ω w σ| ≤ 4 := by
  have ha := prefix_abs_le hJ p d L hctl x (k+1) (Nat.succ_le_of_lt hk) ω w
  have hb := prefix_abs_le hJ p d L hctl x k (Nat.le_of_lt hk) ω w
  have hnn : 0 ≤ sqIncrement p d L x k ω w σ := sq_nonneg _
  rw [abs_of_nonneg hnn]
  exact sq_sub_le_four ha hb

private theorem measurable_pair_proj {Ω P S : Type} [MeasurableSpace Ω] [MeasurableSpace P]
    [MeasurableSpace S] {F : Ω × P → ℝ} (hF : Measurable F) :
    Measurable (fun w : Ω × P × S => F (w.1, w.2.1)) :=
  hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

private theorem measurable_comp_triple {Z Ω P S : Type} [MeasurableSpace Z]
    [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace S]
    {G : Ω × P × S → ℝ} {g : Z → Ω × P × S} (hG : Measurable G) (hg : Measurable g) :
    Measurable (fun z => G (g z)) :=
  hG.comp hg

private theorem noisePart_measurable (d : Dim) (L : Side) :
    Measurable (fun z : Inputs d L → ℝ => noisePart z) :=
  Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)

private theorem pathPart_measurable (d : Dim) (L : Side) :
    Measurable (fun z : Inputs d L → ℝ => pathPart z) :=
  Measurable.of_eval fun i => Measurable.of_eval fun x => measurable_pi_apply (Sum.inr (i, x))

private theorem sqIncrement_measurable (hJ : auxPathPrefixJointStatement) (p : Parameters)
    (d : Dim) (L : Side) (hctl : controls d L) (x : Torus d L) (k : ℕ) (hk : k < depth d) :
    Measurable (fun w : Noise (Torus d L) × Spatial.Path d L × Cube d L =>
      sqIncrement p d L x k w.1 w.2.1 w.2.2) := by
  have m1 := prefix_meas_pair hJ p d L hctl x (k+1) (Nat.succ_le_of_lt hk)
  have m0 := prefix_meas_pair hJ p d L hctl x k (Nat.le_of_lt hk)
  have key := (((measurable_pair_proj (S := Cube d L) m1).sub
    (measurable_pair_proj (S := Cube d L) m0))).pow_const 2
  simp only [sqIncrement]
  exact key

private theorem changeSq_eq (p : Parameters) (d : Dim) (L : Side) (x : Torus d L) (k : ℕ)
    (hIDs : levelIDs p d L) (hk : k < depth d) (z : Inputs d L → ℝ) (σ : Cube d L) :
    changeSq p x k z σ = sqIncrement p d L x k (noisePart z) (pathPart z) σ := by
  have h1 := hIDs (k+1) (Nat.succ_le_of_lt hk) z
  have h0 := hIDs k (Nat.le_of_lt hk) z
  dsimp only at h1 h0
  simp only [changeSq, sqIncrement]
  rw [h1.1 x, h0.1 x]

private theorem changeSq_measurable (hJ : auxPathPrefixJointStatement) (p : Parameters)
    (d : Dim) (L : Side) (hctl : controls d L) (hIDs : levelIDs p d L) (x : Torus d L)
    (k : ℕ) (hk : k < depth d) (σ : Cube d L) :
    Measurable (fun z : Inputs d L → ℝ => changeSq p x k z σ) := by
  have hfun : (fun z : Inputs d L → ℝ => changeSq p x k z σ) =
      fun z => sqIncrement p d L x k (noisePart z) (pathPart z) σ :=
    funext fun z => changeSq_eq p d L x k hIDs hk z σ
  have hm := sqIncrement_measurable hJ p d L hctl x k hk
  have hpair : Measurable (fun z : Inputs d L → ℝ => (noisePart z, (pathPart z, σ))) :=
    (noisePart_measurable d L).prodMk ((pathPart_measurable d L).prodMk measurable_const)
  have hc := measurable_comp_triple hm hpair
  rw [hfun]
  exact hc

public theorem auxPathJumpAverage : Parisi.auxPathJumpAverageStatement := by
  unfold Parisi.auxPathJumpAverageStatement
  intro hAvg hJ p d L hana hctl hIDs x k hk
  unfold AuxPath.jumpAverage AuxPath.boundedObs
  dsimp only
  have hcs : changeSq p x k = fun z σ => sqIncrement p d L x k (noisePart z) (pathPart z) σ :=
    funext fun z => funext fun σ => changeSq_eq p d L x k hIDs hk z σ
  have hT : testOK (sqIncrement p d L x k) 4 := by
    unfold testOK
    exact ⟨by norm_num, sqIncrement_measurable hJ p d L hctl x k hk,
      fun ω w σ => sqIncrement_le hJ p d L hctl x k hk ω w σ⟩
  obtain ⟨-, hAll⟩ := hAvg p d L hana 1
  obtain ⟨hInt, hEq⟩ := hAll (sqIncrement p d L x k) 4 hT
  refine ⟨⟨fun σ => changeSq_measurable hJ p d L hctl hIDs x k hk σ, 4,
    fun z σ => ?_⟩, hInt, ?_⟩
  · rw [changeSq_eq p d L x k hIDs hk z σ]
    exact sqIncrement_le hJ p d L hctl x k hk (noisePart z) (pathPart z) σ
  · rw [hcs]
    exact hEq

end Parisi.AuxPath.Proofs
