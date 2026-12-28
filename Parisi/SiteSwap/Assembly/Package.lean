module
public import Parisi.SiteSwap.Assembly.Score
public import Parisi.SiteSwap.Assembly.Sampling
public import Parisi.SiteSwap.Assembly.Path
public import Parisi.SiteSwap.Assembly.Moment
public import Parisi.Packages.Interface

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Contracts

theorem siteSwapPackage_of_exchange_decay (he : siteSwapExchangeStatement)
    (hm : siteSwapDecayStatement) (hs : siteSwapDisplacementStatement) :
    SiteSwapPackageStatement := by
  intro hscore hmom haux hgeom hrep _ _ p
  obtain ⟨A, hA, ha⟩ := he hscore haux hrep p
  obtain ⟨D, hD, hd⟩ := hm hmom haux hgeom hrep p
  refine ⟨A * D, mul_pos hA hD, ?_⟩
  filter_upwards [hd] with d h
  intro L x y hxy F hF hU
  obtain ⟨s, hne, hrad, rfl⟩ := hs hgeom d L x y hxy
  rw [mul_div_assoc]
  exact (ha d L x s hne F hF hU).trans (mul_le_mul_of_nonneg_left (h L x s hne hrad) hA.le)

theorem siteSwapPackage_of_leaves
    (hpair : siteSwapAbsPairStatement) (htriangle : siteSwapTriangleStatement)
    (hcount : siteSwapCountStatement) (hmass : siteSwapMassIntegralStatement)
    (hcylinder : siteSwapCylinderStatement) (hmixture : siteSwapMixtureStatement)
    (hslots : siteSwapPairSlotsStatement) (hscore : siteSwapScoreSlotsStatement)
    (heval : siteSwapPairEvalStatement) (hshift : siteSwapShiftRowStatement)
    (hrange : siteSwapRangeStatement) (hroot : siteSwapRootStatement) :
    SiteSwapPackageStatement := by
  have hmajor := siteSwapMajorant_of_pair_triangle hpair htriangle
  have hi := siteSwapScoreIntegral_of_majorant_mass hmajor hmass hcount
  have hm := siteSwapRepresentation_of_cylinder_mixture hcylinder hmixture
  have hr := siteSwapRowRelabel_of_pair_eval heval
  have hs := siteSwapSignedSlots_of_pair_score hslots hscore
  have hp := siteSwapPathScore_of_integral_sampling hi hm hr hslots hs
  have hd := siteSwapDerivative_of_path_score hp hslots
  have hb := siteSwapPublic_of_cylinder_mixture hcylinder hmixture
  have he := siteSwapExchange_of_segment (siteSwapSegment_of_derivative hd) hb
  have ht := siteSwapTranslate_of_shift hshift hslots
  have hj := siteSwapJensen_of_representation hm hslots
  have hdecay := siteSwapDecay_of_translate_jensen ht hj hrange hroot
  exact siteSwapPackage_of_exchange_decay he hdecay siteSwapDisplacement_of_geometry

end Parisi
