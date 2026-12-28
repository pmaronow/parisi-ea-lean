-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.Criterion
public import Parisi.Vendor.Spin.SpinGlassOrder.StateSampling
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def liftedTorusLaw {d n : ℕ} (B : Torus d n → ℝ) (t γ : ℝ) : JointLaw d :=
  ⟨torusJointLaw B t γ, inferInstance⟩

def FiniteFieldWindowEstimate : Prop :=
  ∀ (d n : ℕ) (B : Torus d n → ℝ), IsKernel B → ∀ t γ : ℝ, 0 < t → 0 < γ →
    ∀ W : Finset (Lattice d), W.Nonempty → Set.InjOn (residue n) (↑W : Set (Lattice d)) →
      |windowOverlapVariance (liftedTorusLaw B t γ) W -
        3 * connectedWindowAverage (liftedTorusLaw B t γ) W| ≤
      2 / Real.sqrt (γ * (W.card : ℝ))

structure FixedWindowTransfer {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) : Prop where
  variance : ∀ Ks, IsAdmissible K Ks → ∀ j L, TorusSubsequenceConverges Ks t γ j L →
    ∀ W : Finset (Lattice d),
      Tendsto (fun m => windowOverlapVariance (liftedTorusLaw (Ks (j m)) t γ) W)
        atTop (𝓝 (windowOverlapVariance L W))
  connectedPairs : ∀ Ks, IsAdmissible K Ks → ∀ j L, TorusSubsequenceConverges Ks t γ j L →
    ∀ W : Finset (Lattice d),
      Tendsto (fun m => connectedWindowAverage (liftedTorusLaw (Ks (j m)) t γ) W)
        atTop (𝓝 (connectedWindowAverage L W))

private theorem spin_continuous {X : Type} (x : X) :
    Continuous (fun σ : Config X => spin σ x) := by
  exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (continuous_apply x)

theorem magnetization_continuous {X : Type} [Countable X] (x : X) :
    Continuous (fun Γ : State X => magnetization Γ x) := by
  let test : BoundedContinuousFunction (Config X) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, spin_continuous x⟩
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction test

theorem twoPoint_continuous {X : Type} [Countable X] (x y : X) :
    Continuous (fun Γ : State X => twoPoint Γ x y) := by
  let test : BoundedContinuousFunction (Config X) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, (spin_continuous x).mul (spin_continuous y)⟩
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction test

private theorem windowOverlap_cylinder {d : ℕ} (W : Finset (Lattice d)) :
    IsReplicaCylinder (fun σ : Fin 2 → Config (Lattice d) => windowOverlap W (σ 0) (σ 1)) := by
  refine ⟨W, ?_⟩
  intro σ τ h
  change windowOverlap W (σ 0) (σ 1) = windowOverlap W (τ 0) (τ 1)
  unfold windowOverlap
  apply congrArg (fun a : ℝ => a / W.card)
  apply Finset.sum_congr rfl
  intro x hx
  simp only [spin, h 0 x hx, h 1 x hx]

theorem fixedWindowTransfer {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ} :
    FixedWindowTransfer K t γ := by
  constructor
  · intro Ks _ j L hL W
    let f := fun σ : Fin 2 → Config (Lattice d) => windowOverlap W (σ 0) (σ 1)
    have hFirst := replicaCylinderConverges hL (f := f) (windowOverlap_cylinder W)
    have hSq : IsReplicaCylinder (fun σ => f σ ^ 2) := by
      obtain ⟨V, hV⟩ := windowOverlap_cylinder W
      exact ⟨V, fun σ τ heq => congrArg (· ^ 2) (hV σ τ heq)⟩
    have hSecond := replicaCylinderConverges hL hSq
    exact hSecond.sub (hFirst.pow 2)
  · intro Ks _ j L hL W
    have hz (z : Lattice d) :
        Tendsto (fun m => connectedCorrelation (liftedTorusLaw (Ks (j m)) t γ) z)
          atTop (𝓝 (connectedCorrelation L z)) := by
      let test : BoundedContinuousFunction (State (Lattice d)) ℝ := BoundedContinuousFunction.mkOfCompact
        ⟨fun Γ => (twoPoint Γ 0 z - magnetization Γ 0 * magnetization Γ z) ^ 2,
          ((twoPoint_continuous 0 z).sub
            ((magnetization_continuous 0).mul (magnetization_continuous z))).pow 2⟩
      exact hL.2 (test.compContinuous ⟨Prod.snd, continuous_snd⟩)
    unfold connectedWindowAverage
    exact (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => hz (y - x)).div_const _

theorem injective_residue_on_windowCube {d m n : ℕ} (h : 2 * m < n + 2) :
    Set.InjOn (residue n) (↑(windowCube d m) : Set (Lattice d)) := by
  intro x hx y hy hxy
  funext i
  have hxi := (Fintype.mem_piFinset.mp hx) i
  have hyi := (Fintype.mem_piFinset.mp hy) i
  have hx' := Finset.mem_Icc.mp hxi
  have hy' := Finset.mem_Icc.mp hyi
  have hcast : (x i : ZMod (n + 2)) = (y i : ZMod (n + 2)) := congr_fun hxy i
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (n + 2)).mp hcast
  have habs : (y i - x i).natAbs < ((n + 2 : ℕ) : ℤ).natAbs := by
    omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd habs)).symm

theorem fieldWindowIdentity_of_finite_estimate {d : ℕ} {K : Lattice d → ℝ}
    {t γ : ℝ} {L : JointLaw d} (hd : 0 < d) (ht : 0 < t) (hγ : 0 < γ)
    (hFinite : FiniteFieldWindowEstimate) (hTransfer : FixedWindowTransfer K t γ)
    (hL : IsPeriodicLimit K t γ L) (hWindow : CriterionWindow L) : FieldWindowIdentity L := by
  obtain ⟨Ks, hKs, j, hj, hjlim⟩ := hL
  have hsub : TorusSubsequenceConverges Ks t γ j L := ⟨hj, hjlim⟩
  have hb (m : ℕ) :
      |windowOverlapVariance L (windowCube d m) -
        3 * connectedWindowAverage L (windowCube d m)| ≤
          2 / Real.sqrt (γ * ((windowCube d m).card : ℝ)) := by
    have hv := hTransfer.variance Ks hKs j L hsub (windowCube d m)
    have hc := hTransfer.connectedPairs Ks hKs j L hsub (windowCube d m)
    apply le_of_tendsto (hv.sub (hc.const_mul 3)).abs
    have hf : ∀ᶠ n in atTop, IsKernel (Ks n) ∧ 2 * m < n + 2 := by
      filter_upwards [hKs.1, eventually_ge_atTop (2 * m)] with n hn hle
      exact ⟨hn, by omega⟩
    filter_upwards [hj.tendsto_atTop.eventually hf] with k hk
    exact hFinite d (j k) (Ks (j k)) hk.1 t γ ht hγ (windowCube d m)
      ⟨0, zero_mem_windowCube d m⟩ (injective_residue_on_windowCube hk.2)
  have hdecay : Tendsto (fun m => 2 / Real.sqrt (γ * ((windowCube d m).card : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      ((tendsto_const_mul_atTop_of_pos hγ).2 (windowCube_card_tendsto hd)))
  intro ρ ν hρ hν
  have hv := hWindow.variance ρ hρ
  have hc := hWindow.connectedPairs ν hν
  have he := le_of_tendsto_of_tendsto (hv.sub (hc.const_mul 3)).abs hdecay (Eventually.of_forall hb)
  have hz := abs_eq_zero.mp (le_antisymm he (abs_nonneg _))
  linarith

theorem zeroWindowIdentity_of_vanishing_magnetizations {d : ℕ} {L : JointLaw d}
    (h : ∀ᵐ x ∂(L : Measure (DisorderState d)), ∀ z, magnetization x.2 z = 0) :
    ZeroWindowIdentity L := by
  constructor
  · unfold meanOverlap
    apply integral_eq_zero_of_ae
    exact h.mono (fun x hx => by simp [hx])
  · funext z
    unfold connectedCorrelation fullCorrelation
    apply integral_congr_ae
    exact h.mono (fun x hx => by simp [hx])

end
end SpinGlass
