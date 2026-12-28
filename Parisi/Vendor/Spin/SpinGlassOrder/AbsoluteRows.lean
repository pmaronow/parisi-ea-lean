-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Model

@[expose] public section

namespace SpinGlass

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal

noncomputable section

@[fun_prop] theorem bondValue_measurable {α : Type} (e : Sym2 α) :
    Measurable (fun ω : Disorder α => bondValue ω e) := by
  by_cases h : ¬e.IsDiag
  · simpa only [bondValue, dite_eq_left h] using
      (measurable_pi_apply (X := fun _ : Bond α ⊕ α => ℝ) (Sum.inl ⟨e, h⟩))
  · simp only [bondValue, dite_eq_right h]
    exact measurable_const

private theorem bondValue_map {V : Type} [AddCommGroup V] {K : V → ℝ} (hK : IsKernel K)
    (t γ : ℝ) (x y : V) :
    (disorderLaw K t γ).map (fun ω => bondValue ω (Sym2.mk x y)) =
      gaussianReal 0 (Real.toNNReal (t * K (y - x))) := by
  by_cases h : x = y
  · subst y
    simp [bondValue, sub_self, hK.2.1, gaussianReal_zero_var, Measure.map_const]
  · have hdiag : ¬(Sym2.mk x y).IsDiag := by simpa using h
    let e : Bond (V) := ⟨Sym2.mk x y, hdiag⟩
    have horient : e.val.out.1 = x ∧ e.val.out.2 = y ∨ e.val.out.1 = y ∧ e.val.out.2 = x :=
      Sym2.eq_iff.mp (Quot.out_eq (Sym2.mk x y))
    simp only [bondValue, dite_eq_left hdiag, disorderLaw]
    rw [Measure.infinitePi_map_eval]
    change gaussianReal 0 (Real.toNNReal (t * K (e.val.out.2 - e.val.out.1))) = _
    rcases horient with hxy | hyx
    · simp only [hxy.1, hxy.2]
    · simp only [hyx.1, hyx.2]
      rw [← neg_sub y x, hK.2.2.1]

def standardAbsMean : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal |z| ∂standardNormal

theorem standardAbsMean_lt_top : standardAbsMean < ⊤ := by
  have h : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable (by simp)
  simpa [standardAbsMean, standardNormal, Real.norm_eq_abs] using
    (hasFiniteIntegral_iff_norm id).1 h.hasFiniteIntegral

theorem lintegral_abs_gaussianReal (v : ℝ≥0) :
    (∫⁻ z, ENNReal.ofReal |z| ∂gaussianReal 0 v) =
      ENNReal.ofReal (Real.sqrt (v : ℝ)) * standardAbsMean := by
  have hscale := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (v : ℝ))
  have hVariance : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) = v :=
    NNReal.eq (Real.sq_sqrt v.2)
  rw [mul_zero, mul_one, hVariance] at hscale
  rw [← hscale, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (v : ℝ)),
    ENNReal.ofReal_mul (Real.sqrt_nonneg (v : ℝ))]
  rw [lintegral_const_mul _ (by fun_prop), standardAbsMean, standardNormal]

private theorem summable_iff_lattice_row_lt_top {d : ℕ} (ω : Disorder (Lattice d))
    (x : Lattice d) :
    (Summable fun y => |bondValue ω (Sym2.mk x y)|) ↔
      ∑' y, ENNReal.ofReal |bondValue ω (Sym2.mk x y)| < ⊤ := by
  refine ⟨fun h => h.tsum_ofReal_lt_top, fun h => ?_⟩
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal h.ne

theorem measurableSet_hasSummableRows (d : ℕ) :
    MeasurableSet {ω : Disorder (Lattice d) | HasSummableRows ω} := by
  have hset : {ω : Disorder (Lattice d) | HasSummableRows ω} =
      ⋂ x : Lattice d, {ω : Disorder (Lattice d) |
        ∑' y, ENNReal.ofReal |bondValue ω (Sym2.mk x y)| < ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, HasSummableRows,
      summable_iff_lattice_row_lt_top]
  rw [hset]
  exact MeasurableSet.iInter fun x =>
    measurableSet_lt (Measurable.tsum (fun _ => by fun_prop)) measurable_const

theorem lintegral_abs_bondValue {V : Type} [AddCommGroup V] {K : V → ℝ}
    (hK : IsKernel K) {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) (x y : V) :
    (∫⁻ ω, ENNReal.ofReal |bondValue ω (Sym2.mk x y)| ∂disorderLaw K t γ) =
      ENNReal.ofReal (Real.sqrt (t * K (y - x))) * standardAbsMean := by
  rw [← lintegral_map (f := fun z : ℝ => ENNReal.ofReal |z|) (by fun_prop)
      (bondValue_measurable (Sym2.mk x y)),
    bondValue_map hK, lintegral_abs_gaussianReal,
    Real.coe_toNNReal _ (mul_nonneg ht (hK.1 _))]

theorem ae_hasSummableRows {d : ℕ} {K : Lattice d → ℝ}
    (hK : IsKernel K) (hsum : Summable (fun x => Real.sqrt (K x))) {t : ℝ} (ht : 0 ≤ t)
    (γ : ℝ) : ∀ᵐ ω ∂disorderLaw K t γ, HasSummableRows ω := by
  unfold HasSummableRows
  rw [ae_all_iff]
  intro x
  have hreindexed : Summable (fun y => Real.sqrt (t * K (y - x))) := by
    simp_rw [Real.sqrt_mul ht]
    exact ((Equiv.addRight (-x)).summable_iff.mpr hsum).mul_left _
  have hmeas (y : Lattice d) :
      Measurable (fun ω : Disorder (Lattice d) => ENNReal.ofReal |bondValue ω (Sym2.mk x y)|) :=
    by fun_prop
  refine (ae_lt_top' (Measurable.tsum hmeas).aemeasurable ?_).mono fun ω hω =>
    (summable_iff_lattice_row_lt_top ω x).mpr hω
  rw [lintegral_tsum (fun y => (hmeas y).aemeasurable)]
  simp_rw [lintegral_abs_bondValue hK ht γ, ENNReal.tsum_mul_right]
  exact (ENNReal.mul_lt_top hreindexed.tsum_ofReal_lt_top standardAbsMean_lt_top).ne

private theorem incidentAbsSummable {α : Type} (ω : Disorder α) (hω : HasSummableRows ω)
    (x : α) : Summable (fun e : Bond α => if x ∈ e.val then |ω (Sum.inl e)| else 0) := by
  let incident : Set (Bond α) := {e | x ∈ e.val}
  let other : incident → α := fun e => Sym2.Mem.other e.property
  have hother : Function.Injective other := by
    intro e f h
    apply Subtype.ext
    apply Subtype.ext
    calc
      e.val.val = Sym2.mk x (other e) := (Sym2.other_spec e.property).symm
      _ = Sym2.mk x (other f) := congrArg (Sym2.mk x) h
      _ = f.val.val := Sym2.other_spec f.property
  have hsub : Summable (fun e : incident => |ω (Sum.inl e.val)|) := by
    convert (hω x).comp_injective hother using 1
    funext e
    change _ = |bondValue ω (Sym2.mk x (Sym2.Mem.other e.property))|
    rw [Sym2.other_spec]
    simp [bondValue, e.val.property]
  have hindicator := (summable_subtype_iff_indicator (s := incident)
    (f := fun e : Bond α => |ω (Sum.inl e)|)).1 hsub
  convert hindicator using 1
  funext e
  by_cases he : x ∈ e.val
  · rw [ite_eq_left he, Set.indicator_of_mem (show e ∈ incident from he)]
  · rw [ite_eq_right he, Set.indicator_of_notMem (show e ∉ incident from he)]

private theorem abs_spin {α : Type} (σ : Config α) (x : α) : |spin σ x| = 1 := by
  cases h : σ x <;> simp [spin, h]

theorem localBondExponent_abs_summable {α : Type} (Λ : Finset α) (ω : Disorder α)
    (hω : HasSummableRows ω) (σ : Config α) :
    Summable (fun e : Bond α => |if ∃ x ∈ Λ, x ∈ e.val then
      ω (Sum.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2 else 0|) := by
  let rowTerm (x : α) (e : Bond α) : ℝ := if x ∈ e.val then |ω (Sum.inl e)| else 0
  have hnonneg (x : α) (e : Bond α) : 0 ≤ rowTerm x e := by
    unfold rowTerm
    split <;> positivity
  have hsum : Summable (fun e : Bond α => ∑ x ∈ Λ, rowTerm x e) :=
    summable_sum (s := Λ) (fun x _ => incidentAbsSummable ω hω x)
  refine hsum.of_nonneg_of_le (fun _ => abs_nonneg _) fun e => ?_
  by_cases he : ∃ x ∈ Λ, x ∈ e.val
  · simp only [ite_eq_left he, abs_mul, abs_spin, mul_one]
    obtain ⟨x, hx, hxe⟩ := he
    simpa only [rowTerm, ite_eq_left hxe] using
      (Finset.single_le_sum (f := fun y => rowTerm y e) (fun y _ => hnonneg y e) hx)
  · simp only [ite_eq_right he, abs_zero]
    exact Finset.sum_nonneg fun x _ => hnonneg x e

end

end SpinGlass
