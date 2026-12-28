module
public import Parisi.Coherence.Statements.Bounds
public import Parisi.Coherence.Statements.Transport

public section
noncomputable section
open Filter
namespace Parisi
open Contracts Spatial

theorem coherenceBeforeDecay_of_transport
    (ht : CoherenceTransportStatement) (hs : SpectralMomentsStatement) :
    CoherenceBeforeDecayStatement := by
  intro p
  refine (hs p).mono ?_
  intro d hd L x z i j hij
  exact (ht p d L x z i j).trans_le ((hd L .original).2.1 (z-x) i j hij).2

theorem coherenceDisplacement_of_gradient
    (hl : CoherenceLengthStatement) (hg : GrowingComparisonStatement) :
    CoherenceDisplacementStatement := by
  intro p a ha
  refine (hg p a ha).mono ?_
  intro d hd L x z
  exact mul_le_mul_of_nonneg_left (hd L).2 (hl d L x z).1

theorem coherence_of_displacement
    (hl : CoherenceLengthStatement) (hu : CoherenceBeforeDecayStatement)
    (hv : CoherenceDisplacementStatement) : CoherenceStatement := by
  intro p a ha
  refine ((hu p).and (hv p a ha)).mono ?_
  intro d hd L x z i j hij
  exact ⟨hd.1 L x z i j hij, add_le_add le_rfl (hd.2 L x z), (hl d L x z).2⟩

theorem coherenceMargin_of_length
    (hl : CoherenceLengthStatement) (hc : ScalesStatement) : CoherenceMarginStatement := by
  intro d L x z a b h
  have hb := (hl d L x z).2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
  have hp : 0 < scale d a := Real.exp_pos _
  have hq : 0 < scale d (2*a+b) := Real.exp_pos _
  refine (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hq.le)).trans_eq ?_
  rw [two_mul, ← hc.1 d (a+a) b, ← hc.1 d a a, sq, mul_inv,
    mul_inv_cancel_left₀ (mul_ne_zero hp.ne' hp.ne')]

theorem coherenceBall_of_length (hl : CoherenceLengthStatement) : CoherenceBallStatement := by
  intro hg hs hc p a b ha hb
  have hpos : 0 < 2 * a + b := add_pos (mul_pos zero_lt_two ha) hb
  have hdisp := coherenceDisplacement_of_gradient hl hg p _ hpos
  have hmargin := coherenceMargin_of_length hl hc
  refine ((hs p).and hdisp).mono ?_
  intro d hd L x z i j hij hr
  have h := (hd.1 L .original).2.1 (z-x) i j hij
  have hsmall := (hd.2 L x z).trans (hmargin d L x z a b hr)
  exact ⟨h.1.trans hsmall, h.2.trans (add_le_add le_rfl hsmall)⟩

end Parisi
