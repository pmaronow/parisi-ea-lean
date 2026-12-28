module
public import Parisi.Main.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.Main
open Parisi.Contracts Parisi.Targets

theorem periodic_isGibbs_of_specification (hc : PeriodicCompactnessStatement)
    (hs : GibbsSpecificationStatement) : periodic_isGibbsStatement :=
  fun p d P => ⟨hc.2 p d P, hs.2 p d P⟩

theorem mixed_of_neighborhood (hm : MixedPairsStatement) (hl : torus_neighborhoodStatement)
    (p : Parameters) : MixedLaw p (rpc (parisiMeasure p)) :=
  (hm p).2 _ (hl p)

theorem torus_windows_of_coupling (hl : torus_neighborhoodStatement) (hm : MixedPairsStatement)
    (hw : WindowCouplingStatement) (ht : WindowTransferStatement) : torus_windowsStatement := by
  intro p k hk L A hA
  exact ht.1 p _ (hl p) L A (hw p _ (mixed_of_neighborhood hm hl p) hk L A hA)

theorem torus_global_of_windows (hu : UniformLimitsStatement) (hs : ScalesStatement)
    (ht : WindowTransferStatement) (hw : torus_windowsStatement) : torus_globalStatement := by
  intro p a ha n f ε hε
  let r := fun (d : Dim) (L : Side) =>
    average (finite p d L) (fun σ => f (block n (window (whole d L) σ)))
  let b := ∫ R, f (block n R) ∂(rpc (parisiMeasure p)).toMeasure
  apply (hu.2.1 r a b ha).mp _ ε hε
  intro L hL
  have hA := (hs.2 a ha).2.2.2 L hL
  exact ht.2 _ (fun d => finite p d (L d)) (fun d => whole d (L d)) _
    (hw p (k := 1) Nat.one_pos L _ hA) n f

theorem periodic_windows_of_torus (ht : PeriodicApproximationStatement)
    (hw : torus_windowsStatement) : periodic_windowsStatement := by
  intro p k hk P A hA
  exact ht.1 p _ (hw p) hk P A hA

theorem conditional_windows_of_moments (hd : directingLaw_uniqueStatement)
    (ht : torus_windowsStatement) (hp : periodic_windowsStatement) (hq : QuenchedStatement) :
    conditional_windowsStatement := by
  intro p k hk
  have h := (hd (parisiMeasure p)).1
  exact ⟨fun P A hA => hq _ _ k A _ _ h (hp p hk P A hA),
    fun L A hA => hq _ _ k A _ _ h (ht p hk L A hA)⟩

theorem conditional_support_of_moments (hc : cascade_uniqueStatement)
    (hd : directingLaw_uniqueStatement) (hs : SupportStatement) : conditional_supportStatement :=
  fun p => hs _ _ _ (hc (parisiMeasure p)).1 (hd (parisiMeasure p)).1

theorem variance_split_of_four (hc : cascade_uniqueStatement) (hf : FourReplicasStatement)
    (ht : torus_windowsStatement) (hp : periodic_windowsStatement)
    (hs : VarianceSplitStatement) : variance_splitStatement := by
  intro p k hk f
  have h := (hf _ _ (hc (parisiMeasure p)).1).1
  exact ⟨fun P A hA => hs _ _ k A _ _ h (hp p hk P A hA) f,
    fun L A hA => hs _ _ k A _ _ h (ht p hk L A hA) f⟩

theorem positive_bands_of_support (hs : conditional_supportStatement)
    (hq : conditional_windowsStatement) (hb : BandsStatement) : positive_bandsStatement := by
  intro p r I hI δ hδ
  obtain ⟨c,hc,H⟩ := hb (parisiMeasure p) _ (hs p) I hI δ hδ
  refine ⟨c,hc,?_⟩
  intro k hk
  exact ⟨fun P A hA => H _ _ k A ((hq p hk).1 P A hA),
    fun L A hA => H _ _ k A ((hq p hk).2 L A hA)⟩

theorem pair_bound_of_three (p : Parameters) {V : Type} [Countable V] (P : Ensemble V)
    (x y : V) (ε : ℝ) (hε : 0 < ε) (hc : cascade_uniqueStatement)
    (hf : FourReplicasStatement) (ha : CorrelationAlgebraStatement)
    (h : ∀ c, |mixed P x y c - pairMoment (rpc (parisiMeasure p)) c| ≤ ε / 4) :
    pairBound p P x y ε := by
  obtain ⟨hT,hC,_⟩ := ha _ P x y
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hf _ _ (hc (parisiMeasure p)).1
  have e₁ := h .same
  have e₂ := h .share
  have e₃ := h .separate
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃] at e₃
  unfold pairBound
  rw [hT,hC]
  refine ⟨e₁.trans (by linarith), ?_⟩
  unfold variance
  rw [abs_le] at e₁ e₂ e₃ ⊢
  constructor <;> linarith

theorem controls_of_mixed (hl : torus_neighborhoodStatement) (hm : MixedPairsStatement)
    (hc : cascade_uniqueStatement) (hf : FourReplicasStatement) (ha : CorrelationAlgebraStatement)
    (ht : PeriodicApproximationStatement) (p : Parameters) (a : ℝ) (h : 0 < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, InfinitePairControl p a ε d ∧ FinitePairControl p a ε d := by
  filter_upwards [mixed_of_neighborhood hm hl p a h (ε/4) (by positivity)] with d hd
  have H : FinitePairControl p a ε d := fun L x y hxy =>
    pair_bound_of_three p _ x y ε hε hc hf ha (hd L x y hxy)
  exact ⟨ht.2 p a ε d H, H⟩

theorem pair_limits_of_mixed (hl : torus_neighborhoodStatement) (hm : MixedPairsStatement)
    (hc : cascade_uniqueStatement) (hf : FourReplicasStatement) (ha : CorrelationAlgebraStatement)
    (ht : PeriodicApproximationStatement) : pair_limitsStatement := by
  intro p a h ε hε
  filter_upwards [controls_of_mixed hl hm hc hf ha ht p a h ε hε] with d hd
  exact ⟨fun P x y hl hu => hd.1 P x y ⟨hl,hu⟩, fun L x y hl hu => hd.2 L x y ⟨hl,hu⟩⟩

theorem infinite_chi_lower_of_pairs (hp : pair_limitsStatement)
    (hs : SusceptibilityStatement) : infinite_chi_lowerStatement := by
  intro p a ha hv
  filter_upwards [(hs p a ha).2 hv, hp p (a+1) (by linarith) (variance p/6) (by positivity)]
    with d hd h
  exact hd (fun P x y hxy => h.1 P x y hxy.1 hxy.2)

theorem torus_chi_density_of_pairs (hp : pair_limitsStatement)
    (hs : SusceptibilityStatement) : torus_chi_densityStatement := by
  intro p a ha ε hε
  filter_upwards [(hs p a ha).1 ε hε, hp p (a+1) (by linarith) (ε/2) (by positivity)]
    with d hd h
  exact hd (fun L x y hxy => h.2 L x y hxy.1 hxy.2)

theorem correlation_length_of_pairs (hp : pair_limitsStatement) (hl : LengthStatement) :
    correlation_lengthStatement := by
  intro p hv P a
  let b := |a| + 1
  have hab : a ≤ b := (le_abs_self a).trans (le_add_of_nonneg_right zero_le_one)
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [hl p hv b hb, hp p b hb (variance p/12) (by positivity)] with d hd h
  have H : InfinitePairControl p b (variance p / 12) d :=
    fun Q x y hxy => h.1 Q x y hxy.1 hxy.2
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hab) (hd H (P d)).2

def ScalarAlternative : Prop :=
  ∀ p : Parameters, (1 < atValue p → 0 < variance p) ∧
    (atValue p ≤ 1 → parisiMeasure p = diracProba (fixedPoint p))

theorem at_gt_of_split (hat : ScalarAlternative) (hc : cascade_uniqueStatement)
    (hf : FourReplicasStatement) (hs : ScalesStatement) (h : variance_splitStatement) :
    at_gtStatement := by
  intro p hp
  have hv := (hat p).1 hp
  have hw (k : ℕ) (hk : 0 < k) :
      AllWindows p k fun _ P A => ∀ i, splitLimit P (fun d => A d i) Subtype.val (variance p) := by
    have hid : varOf (onSigned (parisiMeasure p)) Subtype.val = variance p :=
      (hf _ _ (hc (parisiMeasure p)).1).2.2.2.2
    have res := h p hk (⟨Subtype.val,continuous_subtype_val⟩ : C(Signed,ℝ))
    rw [← hid]
    exact res
  refine ⟨hv, by positivity, by positivity, hw, ?_⟩
  intro a ha L hL
  exact (hw 1 Nat.one_pos).2 L _ ((hs.2 a ha).2.2.2 L hL) 0

theorem at_le_of_windows (hat : ScalarAlternative) (hc : cascade_uniqueStatement)
    (hl : torus_neighborhoodStatement) (ht : torus_windowsStatement)
    (hp : periodic_windowsStatement) (hd : DiracTestsStatement) : at_leStatement := by
  intro p h
  have hμ := (hat p).2 h
  have hΛ := (hc (parisiMeasure p)).1
  rw [hμ] at hΛ
  refine ⟨hμ, ?_⟩
  intro i j hij
  obtain ⟨hw,hn⟩ := hd p _ hΛ i j hij
  have hl' : LocalLaw p (rpc (diracProba (fixedPoint p))) := hμ ▸ (show
    LocalLaw p (rpc (parisiMeasure p)) from hl p)
  refine ⟨?_, hn hl'⟩
  intro k hk
  constructor
  · intro P A hA
    have hh := hp p hk P A hA
    rw [hμ] at hh
    exact hw _ _ k A hh
  · intro L A hA
    have hh := ht p hk L A hA
    rw [hμ] at hh
    exact hw _ _ k A hh

theorem global_l2_of_jensen (hs : at_leStatement) (hj : GlobalJensenStatement) :
    global_l2_all_sidesStatement := by
  intro p h i j hij ε hε
  filter_upwards [((hs p h).2 i j hij).2 ε hε] with d hd
  exact fun L => (hj p d L i j).2 ε (hd L)

end Parisi.Main
