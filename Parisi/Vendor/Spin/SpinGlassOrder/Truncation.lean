-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Model
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Order.Filter.ENNReal

@[expose] public section

namespace SpinGlass

open Filter
open scoped BigOperators Classical ENNReal Topology

noncomputable section

def shortestRepresentative {d n : ℕ} (z : Torus d n) : Lattice d :=
  fun i => (z i).valMinAbs

def latticeRadius {d : ℕ} (x : Lattice d) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (x i).natAbs)

def fitsTorus {d : ℕ} (n : ℕ) (x : Lattice d) : Prop :=
  ∀ i, 2 * (x i).natAbs < n + 2

theorem shortestRepresentative_injective {d n : ℕ} :
    Function.Injective (shortestRepresentative (d := d) (n := n)) := by
  intro x y h
  funext i
  exact ZMod.injective_valMinAbs (congrFun h i)

theorem shortestRepresentative_residue {d n : ℕ} {x : Lattice d}
    (hx : fitsTorus n x) : shortestRepresentative (residue n x) = x := by
  funext i
  apply (ZMod.valMinAbs_spec _ _).2
  refine ⟨rfl, ?_⟩
  have hfit : 2 * (x i).natAbs < n + 2 := hx i
  have hcast : 2 * ((x i).natAbs : ℤ) < (n + 2 : ℕ) := by exact_mod_cast hfit
  rcases (x i).natAbs_eq with h | h <;> rw [h] at hcast <;> constructor <;> omega

private theorem fits_shortestRepresentative_neg {d n : ℕ} (z : Torus d n) :
    fitsTorus n (shortestRepresentative (-z)) ↔ fitsTorus n (shortestRepresentative z) := by
  simp [fitsTorus, shortestRepresentative, ZMod.natAbs_valMinAbs_neg]

private theorem shortestRepresentative_neg {d n : ℕ} {z : Torus d n}
    (hz : fitsTorus n (shortestRepresentative z)) :
    shortestRepresentative (-z) = -shortestRepresentative z := by
  funext i
  apply ZMod.valMinAbs_neg_of_ne_half
  intro h
  have hval := (ZMod.valMinAbs_mul_two_eq_iff (z i)).2 h
  have hfit : 2 * (z i).valMinAbs.natAbs < n + 2 := hz i
  omega

theorem eventually_fits {d : ℕ} (x : Lattice d) : ∀ᶠ n in atTop, fitsTorus n x := by
  filter_upwards [eventually_ge_atTop (2 * latticeRadius x)] with n hn
  intro i
  have hi : (x i).natAbs ≤ latticeRadius x := Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  omega

theorem eventually_residue_injective {d : ℕ} (s : Finset (Lattice d)) :
    ∀ᶠ n in atTop, Set.InjOn (residue n) (↑s : Set (Lattice d)) := by
  have hfits : ∀ᶠ n in atTop, ∀ z ∈ s, fitsTorus n z :=
    (eventually_all_finset s).2 (fun z _ => eventually_fits z)
  filter_upwards [hfits] with n hn
  intro x hx y hy hxy
  simpa only [shortestRepresentative_residue (hn x hx), shortestRepresentative_residue (hn y hy)] using
    congrArg shortestRepresentative hxy

def cutWeight {d : ℕ} (K : Lattice d → ℝ) (n : ℕ) (x : Lattice d) : ℝ :=
  if fitsTorus n x then K x else 0

def cutMass {d : ℕ} (K : Lattice d → ℝ) (n : ℕ) : ℝ :=
  ∑ z : Torus d n, cutWeight K n (shortestRepresentative z)

def renormalizedTruncation {d : ℕ} (K : Lattice d → ℝ) (n : ℕ) (z : Torus d n) : ℝ :=
  cutWeight K n (shortestRepresentative z) / cutMass K n

private theorem cutMass_eq_tsum {d : ℕ} (K : Lattice d → ℝ) (n : ℕ) :
    cutMass K n = ∑' x, cutWeight K n x := by
  let e : Torus d n ↪ Lattice d := ⟨shortestRepresentative, shortestRepresentative_injective⟩
  rw [tsum_eq_sum (s := Finset.univ.map e)]
  · simp only [cutMass, Finset.sum_map]
    rfl
  · intro x hx
    apply ite_eq_right
    intro h
    exact hx (Finset.mem_map.mpr ⟨residue n x, Finset.mem_univ _,
      shortestRepresentative_residue h⟩)

private theorem cutMass_tendsto {d : ℕ} {K : Lattice d → ℝ} (hK : IsKernel K) :
    Tendsto (cutMass K) atTop (𝓝 1) := by
  change Tendsto (fun n => cutMass K n) atTop (𝓝 1)
  simp_rw [cutMass_eq_tsum, ← hK.2.2.2.2]
  apply tendsto_tsum_of_dominated_convergence hK.2.2.2.1
  · intro x
    apply tendsto_const_nhds.congr'
    exact (eventually_fits x).mono (fun n h => by simp [cutWeight, h])
  · exact Eventually.of_forall fun n x => by
      by_cases h : fitsTorus n x <;> simp [cutWeight, h, abs_of_nonneg (hK.1 x), hK.1 x]

private theorem renormalizedTruncation_kernel {d : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) :
    ∀ᶠ n in atTop, IsKernel (renormalizedTruncation K n) := by
  filter_upwards [(cutMass_tendsto hK).eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hn
  refine ⟨?_, ?_, ?_, (hasSum_fintype _).summable, ?_⟩
  · intro z
    unfold renormalizedTruncation cutWeight
    split <;> exact div_nonneg (by first | exact hK.1 _ | exact le_rfl) hn.le
  · have hzero : shortestRepresentative (0 : Torus d n) = 0 := by
      funext i
      exact ZMod.valMinAbs_zero _
    simp [renormalizedTruncation, cutWeight, hzero, hK.2.1]
  · intro z
    unfold renormalizedTruncation cutWeight
    rw [fits_shortestRepresentative_neg]
    by_cases hz : fitsTorus n (shortestRepresentative z)
    · simp only [ite_eq_left hz, shortestRepresentative_neg hz, hK.2.2.1]
    · simp only [ite_eq_right hz]
  · simp only [tsum_fintype, renormalizedTruncation, ← Finset.sum_div]
    change cutMass K n / cutMass K n = 1
    exact div_self (ne_of_gt hn)

private theorem renormalizedTruncation_local {d : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) (x : Lattice d) :
    Tendsto (fun n => renormalizedTruncation K n (residue n x)) atTop (𝓝 (K x)) := by
  have hquot := Tendsto.div tendsto_const_nhds (cutMass_tendsto hK) one_ne_zero
      (f := fun _ : ℕ => K x)
  rw [div_one] at hquot
  apply hquot.congr'
  exact (eventually_fits x).mono fun n hn => by
    simp [renormalizedTruncation, shortestRepresentative_residue hn, cutWeight, hn]

private theorem renormalizedTruncation_sqrt_le {d n : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) (hn : 1 / 2 < cutMass K n) (z : Torus d n) :
    Real.sqrt (renormalizedTruncation K n z) ≤ 2 * Real.sqrt (K (shortestRepresentative z)) := by
  let x := shortestRepresentative z
  have hcut : cutWeight K n x ≤ K x := by
    unfold cutWeight
    split <;> simp [hK.1 x]
  have hmass : 0 < cutMass K n := lt_trans (by norm_num) hn
  have hnormalize : renormalizedTruncation K n z ≤ 4 * K x := by
    change cutWeight K n x / cutMass K n ≤ _
    apply (div_le_iff₀ hmass).2
    refine hcut.trans ?_
    nlinarith [mul_nonneg (hK.1 x) (sub_nonneg.mpr hn.le)]
  calc
    _ ≤ Real.sqrt (4 * K x) := Real.sqrt_le_sqrt hnormalize
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt]

private def latticeSqrtTailTerm {d : ℕ} (K : Lattice d → ℝ) (R : ℕ) (x : Lattice d) : ℝ :=
  if R < latticeRadius x then 2 * Real.sqrt (K x) else 0

private theorem latticeSqrtTailTerm_nonneg {d : ℕ} (K : Lattice d → ℝ) (R : ℕ) (x : Lattice d) :
    0 ≤ latticeSqrtTailTerm K R x := by
  unfold latticeSqrtTailTerm
  split <;> positivity

private theorem latticeSqrtTailTerm_bound {d : ℕ} (K : Lattice d → ℝ) (R : ℕ) (x : Lattice d) :
    latticeSqrtTailTerm K R x ≤ 2 * Real.sqrt (K x) := by
  unfold latticeSqrtTailTerm
  split
  · exact le_rfl
  · positivity

private theorem latticeSqrtTailTerm_summable {d : ℕ} {K : Lattice d → ℝ}
    (hK : Summable (fun z => Real.sqrt (K z))) (R : ℕ) :
    Summable (latticeSqrtTailTerm K R) :=
  Summable.of_nonneg_of_le (latticeSqrtTailTerm_nonneg K R)
    (latticeSqrtTailTerm_bound K R) (hK.mul_left 2)

private theorem latticeSqrtTail_tendsto {d : ℕ} {K : Lattice d → ℝ}
    (hK : Summable (fun z => Real.sqrt (K z))) :
    Tendsto (fun R => ∑' x, ENNReal.ofReal (latticeSqrtTailTerm K R x)) atTop (𝓝 0) := by
  simp_rw [← ENNReal.ofReal_tsum_of_nonneg (latticeSqrtTailTerm_nonneg K _)
    (latticeSqrtTailTerm_summable hK _)]
  have h : Tendsto (fun R => ∑' x, latticeSqrtTailTerm K R x) atTop (𝓝 (∑' _ : Lattice d, 0)) := by
    apply tendsto_tsum_of_dominated_convergence (hK.mul_left 2)
    · intro x
      apply tendsto_const_nhds.congr'
      exact (eventually_ge_atTop (latticeRadius x)).mono (fun R h => by
        simp [latticeSqrtTailTerm, not_lt.mpr h])
    · exact Eventually.of_forall fun R x => by
        rw [Real.norm_of_nonneg (latticeSqrtTailTerm_nonneg K R x)]
        exact latticeSqrtTailTerm_bound K R x
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

private theorem renormalizedTruncation_sqrtTail_le {d n : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) (hn : 1 / 2 < cutMass K n) (R : ℕ) :
    torusSqrtTail (renormalizedTruncation K n) R ≤
      ∑' x, ENNReal.ofReal (latticeSqrtTailTerm K R x) := by
  calc
    _ ≤ ∑ z : Torus d n, ENNReal.ofReal (latticeSqrtTailTerm K R (shortestRepresentative z)) := by
      apply Finset.sum_le_sum
      intro z _
      have hrad : residueSize z = latticeRadius (shortestRepresentative z) := rfl
      rw [hrad]
      by_cases hz : R < latticeRadius (shortestRepresentative z)
      · simpa [latticeSqrtTailTerm, hz] using
          ENNReal.ofReal_le_ofReal (renormalizedTruncation_sqrt_le hK hn z)
      · simp [latticeSqrtTailTerm, hz]
    _ ≤ _ := by
      simpa only [tsum_fintype] using
        ENNReal.tsum_comp_le_tsum_of_injective shortestRepresentative_injective
          (fun x => ENNReal.ofReal (latticeSqrtTailTerm K R x))

theorem renormalizedTruncation_isAdmissible {d : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) (hsum : Summable (fun z => Real.sqrt (K z))) :
    IsAdmissible K (renormalizedTruncation K) := by
  refine ⟨renormalizedTruncation_kernel hK, renormalizedTruncation_local hK, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (latticeSqrtTail_tendsto hsum) (fun _ => zero_le) ?_
  intro R
  apply limsup_le_of_le
  · isBoundedDefault
  · filter_upwards [(cutMass_tendsto hK).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn
    exact renormalizedTruncation_sqrtTail_le hK hn R

theorem exists_admissible {d : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) (hsum : Summable (fun z => Real.sqrt (K z))) :
    ∃ Ks, IsAdmissible K Ks :=
  ⟨_, renormalizedTruncation_isAdmissible hK hsum⟩

end

end SpinGlass
