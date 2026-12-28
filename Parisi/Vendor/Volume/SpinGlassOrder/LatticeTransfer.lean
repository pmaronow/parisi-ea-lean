-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.Torus
public import Parisi.Vendor.Spin.SpinGlassOrder.Truncation

@[expose] public section

namespace SpinGlass

open Filter Set
open scoped BigOperators ENNReal Topology

noncomputable section

private theorem residue_neg {d : ℕ} (n : ℕ) (x : Lattice d) :
    residue n (-x) = -residue n x := by
  funext i
  simp [residue]

private theorem residue_zero (d n : ℕ) : residue n (0 : Lattice d) = 0 := by
  funext i
  simp [residue]

theorem eventually_residue_eq_zero_iff {d : ℕ} (z : Lattice d) :
    ∀ᶠ n in atTop, residue n z = 0 ↔ z = 0 := by
  classical
  filter_upwards [eventually_residue_injective ({z, 0} : Finset (Lattice d))] with n h
  constructor
  · intro hz
    exact h (by simp) (by simp) (hz.trans (residue_zero d n).symm)
  · rintro rfl
    exact residue_zero d n

theorem reduceDisplacements_eq_sum {d : ℕ} (n : ℕ) (D : Lattice d → ℝ)
    (s : Finset (Lattice d)) (hs : Function.support D ⊆ ↑s) (u : Torus d n) :
    reduceDisplacements n D u = ∑ z ∈ s, if residue n z = u then D z else 0 := by
  classical
  unfold reduceDisplacements
  apply tsum_eq_sum
  intro z hzs
  have hz : D z = 0 := not_not.mp (fun hd => hzs (hs hd))
  simp [hz]

theorem reduceDisplacements_at_residue {d n : ℕ} {D : Lattice d → ℝ}
    {s : Finset (Lattice d)} (hs : Function.support D ⊆ ↑s)
    (hinj : Set.InjOn (residue n) (↑s : Set (Lattice d))) {x : Lattice d} (hx : x ∈ s) :
    reduceDisplacements n D (residue n x) = D x := by
  classical
  rw [reduceDisplacements_eq_sum n D s hs, Finset.sum_eq_single_of_mem x hx]
  · simp
  · intro y hy hyx
    exact ite_eq_right (fun heq => hyx (hinj hy hx heq))

theorem sum_reduceDisplacements {d : ℕ} (n : ℕ) {D : Lattice d → ℝ}
    (hD : (Function.support D).Finite) :
    (∑ u : Torus d n, reduceDisplacements n D u) = ∑' z, D z := by
  classical
  let s := hD.toFinset
  have hs : Function.support D ⊆ ↑s := by simp [s]
  simp_rw [reduceDisplacements_eq_sum n D s hs]
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ s, D z := by
      apply Finset.sum_congr rfl
      intro z _
      simp [eq_comm]
    _ = _ := (tsum_eq_sum (fun z hz => not_not.mp (fun h => hz (hs h)))).symm

theorem eventually_reduced_kernel {d : ℕ} {D : Lattice d → ℝ}
    (hD : IsKernel D) (hDs : (Function.support D).Finite) :
    ∀ᶠ n in atTop, IsKernel (reduceDisplacements n D) := by
  classical
  let s := insert 0 hDs.toFinset
  have hs : Function.support D ⊆ ↑s := fun x hx => Finset.mem_insert_of_mem (hDs.mem_toFinset.mpr hx)
  filter_upwards [eventually_residue_injective s] with n hn
  refine ⟨fun u => ?_, ?_, fun u => ?_, (hasSum_fintype _).summable, ?_⟩
  · rw [reduceDisplacements_eq_sum n D s hs]
    exact Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hD.1 x])
  · simpa only [residue_zero, hD.2.1] using
      reduceDisplacements_at_residue hs hn (Finset.mem_insert_self 0 _)
  · unfold reduceDisplacements
    nth_rw 1 [← (Equiv.neg (Lattice d)).tsum_eq]
    simp [residue_neg, hD.2.2.1]
  · rw [tsum_fintype, sum_reduceDisplacements n hDs, hD.2.2.2.2]

theorem eventually_reduce_domination {d : ℕ} {K : Lattice d → ℝ}
    {Ks : ∀ n, Torus d n → ℝ} (hKs : IsAdmissible K Ks) {D : Lattice d → ℝ}
    (hD : ∀ z, 0 ≤ D z) (hDs : (Function.support D).Finite) {τ : ℝ} (hτ : 0 < τ)
    (hdom : ∀ z, τ * D z ≤ K z) :
    ∀ᶠ n in atTop, ∀ u, τ * reduceDisplacements n D u / 2 ≤ Ks n u := by
  classical
  let s := hDs.toFinset
  have hs : Function.support D ⊆ ↑s := by simp [s]
  have hlocal : ∀ᶠ n in atTop, ∀ z ∈ s, τ * D z / 2 ≤ Ks n (residue n z) := by
    apply (eventually_all_finset s).2
    intro z hz
    have hpos : 0 < D z := lt_of_le_of_ne (hD z) (Ne.symm (hDs.mem_toFinset.mp hz))
    have hlt : τ * D z / 2 < K z := by nlinarith only [hdom z, mul_pos hτ hpos]
    exact ((hKs.2.1 z).eventually_const_lt hlt).mono fun _ => le_of_lt
  filter_upwards [eventually_residue_injective s, hlocal, hKs.1] with n hinj hlow hn u
  by_cases h : u ∈ s.image (residue n)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    rw [reduceDisplacements_at_residue hs hinj hx]
    exact hlow x hx
  · have hz : reduceDisplacements n D u = 0 := by
      rw [reduceDisplacements_eq_sum n D s hs]
      exact Finset.sum_eq_zero fun x hx => ite_eq_right (fun e => h (Finset.mem_image.mpr ⟨x, hx, e⟩))
    simpa [hz] using hn.1 u

def liftTorusWeights {d n : ℕ} (B : Torus d n → ℝ) : Lattice d → ℝ :=
  Function.extend shortestRepresentative B (fun _ => 0)

@[simp] theorem liftTorusWeights_at_shortest {d n : ℕ} (B : Torus d n → ℝ) (u : Torus d n) :
    liftTorusWeights B (shortestRepresentative u) = B u :=
  shortestRepresentative_injective.extend_apply B _ u

private theorem liftTorusWeights_zero_of_not_range {d n : ℕ} (B : Torus d n → ℝ)
    {z : Lattice d} (hz : z ∉ Set.range (shortestRepresentative (n := n))) : liftTorusWeights B z = 0 :=
  Function.extend_apply' B _ z hz

private theorem sum_liftTorusWeights_at_positions {d n : ℕ} (B : Torus d n → ℝ)
    {f : Lattice d → ℝ → ℝ} (hf : ∀ z, f z 0 = 0) :
    (∑' z, f z (liftTorusWeights B z)) =
      ∑ u : Torus d n, f (shortestRepresentative u) (B u) := by
  classical
  let e : Torus d n ↪ Lattice d := ⟨shortestRepresentative, shortestRepresentative_injective⟩
  rw [tsum_eq_sum (s := Finset.univ.map e)]
  · simp [e, Finset.sum_map]
  · intro z hz
    have hv : z ∉ Set.range (shortestRepresentative (n := n)) := by
      rintro ⟨u, rfl⟩
      exact hz (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    rw [liftTorusWeights_zero_of_not_range B hv, hf]

private theorem sum_liftTorusWeights {d n : ℕ} (B : Torus d n → ℝ)
    {f : ℝ → ℝ} (hf : f 0 = 0) :
    (∑' z, f (liftTorusWeights B z)) = ∑ u : Torus d n, f (B u) :=
  sum_liftTorusWeights_at_positions B (f := fun _ => f) (fun _ => hf)

private theorem liftTorusWeights_support {d n : ℕ} (B : Torus d n → ℝ) :
    (Function.support (liftTorusWeights B)).Finite :=
  (Set.finite_range (shortestRepresentative (n := n))).subset fun _ h =>
    Classical.byContradiction (fun hh => h (liftTorusWeights_zero_of_not_range B hh))

private theorem liftTorusWeights_nonneg {d n : ℕ} (B : Torus d n → ℝ) (h : IsKernel B)
    (z : Lattice d) : 0 ≤ liftTorusWeights B z := by
  by_cases hz : z ∈ Set.range (shortestRepresentative (n := n))
  · obtain ⟨u, rfl⟩ := hz
    simpa using h.1 u
  · simp [liftTorusWeights_zero_of_not_range B hz]

private theorem liftTorusWeights_summable {d n : ℕ} (B : Torus d n → ℝ) :
    Summable (liftTorusWeights B) := by
  classical
  let h := liftTorusWeights_support B
  exact summable_of_ne_finset_zero (s := h.toFinset) fun z hz =>
    not_not.mp (fun hn => hz (h.mem_toFinset.mpr hn))

private theorem liftTorusWeights_total {d n : ℕ} (B : Torus d n → ℝ) (hB : IsKernel B) :
    (∑' z, liftTorusWeights B z) = 1 := by
  exact (sum_liftTorusWeights B (f := id) rfl).trans
    (by simpa only [tsum_fintype, id_eq] using hB.2.2.2.2)

private theorem probability_le_one {α : Type*} {p : α → ℝ} (hp : Summable p)
    (hpn : ∀ x, 0 ≤ p x) (hpm : (∑' x, p x) = 1) (x : α) : p x ≤ 1 :=
  hpm ▸ hp.le_tsum x (fun y _ => hpn y)

private theorem liftTorusWeights_tendsto {d : ℕ} {K : Lattice d → ℝ}
    {Ks : ∀ n, Torus d n → ℝ} (hKs : IsAdmissible K Ks) (z : Lattice d) :
    Tendsto (fun n => liftTorusWeights (Ks n) z) atTop (𝓝 (K z)) := by
  apply (hKs.2.1 z).congr'
  filter_upwards [eventually_fits z] with n hn
  exact ((congrArg (liftTorusWeights (Ks n)) (shortestRepresentative_residue hn).symm).trans
    (liftTorusWeights_at_shortest _ _)).symm

theorem liftedTorusWeights_l1_tendsto_zero {d : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) {Ks : ∀ n, Torus d n → ℝ} (hKs : IsAdmissible K Ks) :
    Tendsto (fun n => ∑' z, |liftTorusWeights (Ks n) z - K z|) atTop (𝓝 0) := by
  classical
  let p := fun n => liftTorusWeights (Ks n)
  have hpoint (z : Lattice d) : Tendsto (fun n => p n z) atTop (𝓝 (K z)) :=
    liftTorusWeights_tendsto hKs z
  have hmin : Tendsto (fun n => ∑' z, min (p n z) (K z)) atTop (𝓝 1) := by
    rw [← hK.2.2.2.2]
    apply tendsto_tsum_of_dominated_convergence hK.2.2.2.1
    · intro z
      simpa using (hpoint z).min (tendsto_const_nhds (x := K z))
    · filter_upwards [hKs.1] with n hn z
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (liftTorusWeights_nonneg _ hn z) (hK.1 z))]
      exact min_le_right _ _
  have hlim : Tendsto (fun n => 1 + 1 - 2 * ∑' z, min (p n z) (K z)) atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub (hmin.const_mul 2) using 1
    norm_num
  apply hlim.congr'
  filter_upwards [hKs.1] with n hn
  have hp : Summable (p n) := liftTorusWeights_summable _
  have hpn := liftTorusWeights_nonneg (Ks n) hn
  have hpm : (∑' z, p n z) = 1 := liftTorusWeights_total _ hn
  have hminsum : Summable (fun z => min (p n z) (K z)) :=
    Summable.of_nonneg_of_le (fun z => le_min (hpn z) (hK.1 z))
      (fun z => min_le_right _ _) hK.2.2.2.1
  have habs (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [habs]
  rw [(hp.add hK.2.2.2.1).tsum_sub (hminsum.mul_left 2), hp.tsum_add hK.2.2.2.1,
    tsum_mul_left, hpm, hK.2.2.2.2]

private def radialWeightTail {d : ℕ} (R : ℕ) (f : Lattice d → ℝ) (z : Lattice d) : ℝ :=
  if R < latticeRadius z then f z else 0

private theorem radialWeightTail_summable {d : ℕ} {f : Lattice d → ℝ} (R : ℕ)
    (hf : Summable f) (hn : ∀ z, 0 ≤ f z) : Summable (radialWeightTail R f) := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) hf <;>
    unfold radialWeightTail <;> split <;> simp [hn z]

private theorem radialWeightTail_tendsto {d : ℕ} {f : Lattice d → ℝ}
    (hf : Summable f) (hn : ∀ z, 0 ≤ f z) :
    Tendsto (fun R => ∑' z, radialWeightTail R f z) atTop (𝓝 0) := by
  have h : Tendsto (fun R => ∑' z, radialWeightTail R f z) atTop
      (𝓝 (∑' _ : Lattice d, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hf
    · intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (latticeRadius z)] with R hR
      simp [radialWeightTail, not_lt.mpr hR]
    · exact Eventually.of_forall fun R z => by
        by_cases hR : R < latticeRadius z
        · simp [radialWeightTail, hR, Real.norm_of_nonneg (hn z)]
        · simp [radialWeightTail, hR, hn z]
  simpa only [tsum_zero] using h

private theorem sqrt_liftTorusWeights_summable {d n : ℕ} (B : Torus d n → ℝ) :
    Summable (fun z => Real.sqrt (liftTorusWeights B z)) := by
  classical
  let h := liftTorusWeights_support B
  refine summable_of_ne_finset_zero (s := h.toFinset) fun z hz => ?_
  have hzero : liftTorusWeights B z = 0 := by
    by_contra hne
    exact hz (h.mem_toFinset.mpr hne)
  rw [hzero, Real.sqrt_zero]

theorem liftedTorusSqrtTail_eq {d n : ℕ} (B : Torus d n → ℝ) (R : ℕ) :
    ENNReal.ofReal (∑' z, if R < latticeRadius z then Real.sqrt (liftTorusWeights B z) else 0) =
      torusSqrtTail B R := by
  rw [sum_liftTorusWeights_at_positions B
    (f := fun z w => if R < latticeRadius z then Real.sqrt w else 0) (fun z => by simp)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => by split <;> positivity), torusSqrtTail]
  apply Finset.sum_congr rfl
  intro u _
  change ENNReal.ofReal (if R < residueSize u then Real.sqrt (B u) else 0) = _
  by_cases h : R < residueSize u <;> simp [h]

theorem liftedTorusSqrtWeights_l1_tendsto_zero {d : ℕ} {K : Lattice d → ℝ}
    (hsum : Summable (fun z => Real.sqrt (K z))) {Ks : ∀ n, Torus d n → ℝ}
    (hKs : IsAdmissible K Ks) :
    Tendsto (fun n => ∑' z, |Real.sqrt (liftTorusWeights (Ks n) z) - Real.sqrt (K z)|)
      atTop (𝓝 0) := by
  classical
  let p (n : ℕ) (z : Lattice d) := Real.sqrt (liftTorusWeights (Ks n) z)
  let q (z : Lattice d) := Real.sqrt (K z)
  let err (n : ℕ) (z : Lattice d) := |p n z - q z|
  have hp (n : ℕ) : Summable (p n) := sqrt_liftTorusWeights_summable (Ks n)
  have hpNonneg (n : ℕ) (z : Lattice d) : 0 ≤ p n z := Real.sqrt_nonneg _
  have hqNonneg (z : Lattice d) : 0 ≤ q z := Real.sqrt_nonneg _
  have hLocal (z : Lattice d) : Tendsto (fun n => err n z) atTop (𝓝 0) := by
    have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp (liftTorusWeights_tendsto hKs z)
    simpa only [Real.dist_eq, Function.comp_apply, err, p, q] using
      tendsto_iff_dist_tendsto_zero.mp hSqrt
  change Tendsto (fun n => ∑' z, err n z) atTop (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hThird : 0 < ε / 3 := by positivity
  have hSmallLattice : ∀ᶠ R in atTop, (∑' z, radialWeightTail R q z) < ε / 3 :=
    (radialWeightTail_tendsto hsum hqNonneg).eventually (Iio_mem_nhds hThird)
  have hSmallTorus : ∀ᶠ R in atTop,
      limsup (fun n => torusSqrtTail (Ks n) R) atTop < ENNReal.ofReal (ε / 3) :=
    hKs.2.2.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hThird))
  obtain ⟨R, hLattice, hTorus⟩ := (hSmallLattice.and hSmallTorus).exists
  have hEventuallyTorus : ∀ᶠ n in atTop, (∑' z, radialWeightTail R (p n) z) < ε / 3 := by
    filter_upwards [eventually_lt_of_limsup_lt hTorus] with n hn
    apply (ENNReal.ofReal_lt_ofReal_iff hThird).1
    simpa only [p, radialWeightTail, liftedTorusSqrtTail_eq] using hn
  have hFinite : Tendsto (fun n => ∑ z ∈ windowCube d R, err n z) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (windowCube d R) (fun z _ => hLocal z))
  have hCube (z : Lattice d) : z ∈ windowCube d R ↔ latticeRadius z ≤ R := by
    simp only [windowCube, Fintype.mem_piFinset, Finset.mem_Icc, latticeRadius,
      Finset.sup_le_iff, Finset.mem_univ, true_implies]
    constructor <;> intro h i <;> have hi := h i <;> omega
  have hSmallFinite : ∀ᶠ n in atTop, (∑ z ∈ windowCube d R, err n z) < ε / 3 :=
    hFinite.eventually (Iio_mem_nhds hThird)
  filter_upwards [hEventuallyTorus, hSmallFinite] with n hn hNear
  let inside (z : Lattice d) := if z ∈ windowCube d R then err n z else 0
  have hInside : Summable inside := summable_of_ne_finset_zero (s := windowCube d R)
    (fun z hz => by simp [inside, hz])
  have hSumInside : (∑' z, inside z) = ∑ z ∈ windowCube d R, err n z := by
    rw [tsum_eq_sum (s := windowCube d R) (fun z hz => by simp [inside, hz])]
    exact Finset.sum_congr rfl fun z hz => by simp [inside, hz]
  have hpTail := radialWeightTail_summable R (hp n) (hpNonneg n)
  have hqTail := radialWeightTail_summable R hsum hqNonneg
  have hSplit : (∑' z, err n z) ≤ (∑ z ∈ windowCube d R, err n z) +
      (∑' z, radialWeightTail R (p n) z) + (∑' z, radialWeightTail R q z) := by
    rw [← hSumInside, ← hInside.tsum_add hpTail, ← (hInside.add hpTail).tsum_add hqTail]
    refine ((hp n).sub hsum).abs.tsum_le_tsum ?_ ((hInside.add hpTail).add hqTail)
    intro z
    change |p n z - q z| ≤ inside z + radialWeightTail R (p n) z + radialWeightTail R q z
    by_cases hFar : R < latticeRadius z
    · have hOut : z ∉ windowCube d R := fun hz => hFar.not_ge ((hCube z).mp hz)
      simp only [inside, ite_eq_right hOut, radialWeightTail, ite_eq_left hFar, zero_add]
      exact abs_le.mpr ⟨by linarith [hpNonneg n z], by linarith [hqNonneg z]⟩
    · have hIn := (hCube z).mpr (le_of_not_gt hFar)
      simp [inside, hIn, radialWeightTail, hFar, err]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
  exact hSplit.trans_lt (by linarith only [hNear, hn, hLattice])

theorem torusSqrtWeightSum_tendsto {d : ℕ} {K : Lattice d → ℝ}
    (hsum : Summable (fun z => Real.sqrt (K z))) {Ks : ∀ n, Torus d n → ℝ}
    (hKs : IsAdmissible K Ks) :
    Tendsto (fun n => ∑ u : Torus d n, Real.sqrt (Ks n u)) atTop
      (𝓝 (∑' z, Real.sqrt (K z))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (liftedTorusSqrtWeights_l1_tendsto_zero hsum hKs)
  refine Eventually.of_forall fun n => ?_
  rw [Real.dist_eq, ← sum_liftTorusWeights (Ks n) (f := Real.sqrt) Real.sqrt_zero,
    ← (sqrt_liftTorusWeights_summable (Ks n)).tsum_sub hsum]
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using
    norm_tsum_le_tsum_norm (((sqrt_liftTorusWeights_summable (Ks n)).sub hsum).norm)

theorem torusSquareMass_tendsto {d : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) {Ks : ∀ n, Torus d n → ℝ} (hKs : IsAdmissible K Ks) :
    Tendsto (fun n => finiteSquaredMass (Ks n)) atTop (𝓝 (kernelSquareMass K)) := by
  classical
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun n => 2 * ∑' z, |liftTorusWeights (Ks n) z - K z|) atTop (𝓝 0) := by
    simpa only [mul_zero] using (liftedTorusWeights_l1_tendsto_zero hK hKs).const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hKs.1] with n hn
  let p := liftTorusWeights (Ks n)
  have hp : Summable p := liftTorusWeights_summable _
  have hpn := liftTorusWeights_nonneg (Ks n) hn
  have hpm : (∑' z, p z) = 1 := liftTorusWeights_total _ hn
  have hpone := probability_le_one hp hpn hpm
  have hKone := probability_le_one hK.2.2.2.1 hK.1 hK.2.2.2.2
  have hpsq : Summable (fun z => p z ^ 2) := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun z => by nlinarith only [hpn z, mul_nonneg (hpn z) (sub_nonneg.mpr (hpone z))]) hp
  have hKsq : Summable (fun z => K z ^ 2) := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun z => by nlinarith only [hK.1 z, mul_nonneg (hK.1 z) (sub_nonneg.mpr (hKone z))]) hK.2.2.2.1
  have hs : (∑' z, p z ^ 2) = finiteSquaredMass (Ks n) :=
    sum_liftTorusWeights _ (f := fun a => a ^ 2) (by simp)
  rw [Real.dist_eq, ← hs, show kernelSquareMass K = ∑' z, K z ^ 2 from rfl,
    ← hpsq.tsum_sub hKsq, ← tsum_mul_left]
  have hnorm := norm_tsum_le_tsum_norm ((hpsq.sub hKsq).norm)
  simp only [Real.norm_eq_abs] at hnorm
  apply hnorm.trans
  apply Summable.tsum_le_tsum (fun z => ?_) (hpsq.sub hKsq).abs ((hp.sub hK.2.2.2.1).abs.mul_left 2)
  change |p z ^ 2 - K z ^ 2| ≤ 2 * |p z - K z|
  calc
    |p z ^ 2 - K z ^ 2| = (p z + K z) * |p z - K z| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hpn z) (hK.1 z))]
    _ ≤ 2 * |p z - K z| := mul_le_mul_of_nonneg_right
      (by linarith only [hpone z, hKone z]) (abs_nonneg _)

theorem latticeKernelTransfer {d : ℕ} {K : Lattice d → ℝ} (hK : IsKernel K) :
    LatticeKernelTransfer K := by
  constructor
  · intro Ks hKs
    exact torusSquareMass_tendsto hK hKs
  · intro D hD hDs
    exact eventually_reduced_kernel hD hDs
  · intro Ks hKs D hD hDs τ hτ hdom
    exact eventually_reduce_domination hKs hD.1 hDs hτ hdom

end
end SpinGlass
