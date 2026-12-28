module

public import Parisi.PeriodicApproximation.Statements.Windows
public import Parisi.PeriodicApproximation.Assembly.Projection
public import Parisi.PeriodicApproximation.Assembly.Witness

@[expose] public section
open MeasureTheory Filter Topology
namespace Parisi

theorem paFindSide : PaFindSideStatement := by
  intro hg d U L hL u v hv
  have hp : 0 < 1 / (d.val : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr d.property)
  obtain ⟨n, hi, he⟩ := ((hL.eventually ((hg d).2.1 U)).and
    (Metric.tendsto_nhds.1 hv _ hp)).exists
  exact ⟨n, hi, by rw [← Real.dist_eq]; exact he.le⟩

theorem paSideChoice_of_witness (hwit : PaWitnessStatement) (hb : PaTupleTestStatement)
    (hfind : PaFindSideStatement) (hlift : PaWindowLiftStatement) : PaSideChoiceStatement := by
  intro hg hs hw hr p d P k A f
  obtain ⟨L, _, hL, hlim⟩ := hwit hs hw p d P
  obtain ⟨H, hH, _, hInt⟩ := hb hw hr (Lattice d) k A f
  obtain ⟨n, hi, he⟩ := hfind hg d (unionOf A) L hL _ _ (hlim H)
  refine ⟨L n, hi, ?_⟩
  have eqn : (∫ G, H (G.map (paRepeat (L n))) ∂(finite p d (L n)).toMeasure) =
      average (finite p d (L n)) (fun σ => f fun i => window (projectWindow (L n) (A i)) σ) :=
    integral_congr_ae (Eventually.of_forall fun G =>
      (hH _).trans ((hlift hr d (L n) k A hi).2 f G))
  rw [eqn, (hInt (infinite P)).2] at he
  exact he

theorem paSqueeze : PaSqueezeStatement := by
  intro u v c hu he
  have hε : Tendsto (fun d : Dim => 1 / (d.val : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_PNat_val_atTop_atTop
  exact hu.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun d => by rw [Real.dist_eq]; exact he d) hε)

theorem paDiagonal : PaDiagonalStatement := by
  intro k Λ f
  exact ⟨measurable_pi_iff.mpr fun _ => measurable_id,
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

theorem paWindows_of_choice (hc : PaSideChoiceStatement) (ha : PaAdmissibleStatement)
    (hε : PaSqueezeStatement) : PaWindowsStatement := by
  intro hg hs hw hr p Λ htor k hk P A hA f
  choose L hi he using fun d => hc hg hs hw hr p d (P d) k (A d) f
  exact hε _ _ _ (htor hk L _ (ha hg k A L hA hi) f) he

theorem paWindows_of_leaves (hi : PaWindowImageStatement) (hm : PaReplicaMapStatement)
    (ht : PaWindowIntegralStatement) (ha : PaImageSizesStatement) (hl : PaMarginalStatement)
    (hs : PaStateIntegralStatement) (hb : PaTupleTestStatement) : PaWindowsStatement :=
  paWindows_of_choice (paSideChoice_of_witness (paWitness_of_leaves hm hl hs)
    hb paFindSide (paWindowLift_of_image hi hm ht)) (paAdmissible_of_image hi ha) paSqueeze

end Parisi
