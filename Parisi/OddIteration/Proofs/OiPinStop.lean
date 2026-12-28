module
public import Parisi.OddIteration.Statements.Pinned

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private theorem pinStop_chain (a q c r hM bP b e : ℝ) (ha : 0 ≤ a) (hbP : 0 ≤ bP)
    (hbb : bP ≤ b) (he : 0 ≤ e) (hM0 : 0 ≤ hM) (hq : |q| ≤ bP * c)
    (hstop : a * c ≤ e * r) (hr : r ≤ hM) : |a * q| ≤ 1 * (b * e * hM) := by
  rw [abs_mul, abs_of_nonneg ha]
  calc a * |q| ≤ a * (bP * c) := mul_le_mul_of_nonneg_left hq ha
    _ = bP * (a * c) := by ring
    _ ≤ bP * (e * r) := mul_le_mul_of_nonneg_left hstop hbP
    _ ≤ bP * (e * hM) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr he) hbP
    _ ≤ b * (e * hM) := mul_le_mul_of_nonneg_right hbb (mul_nonneg he hM0)
    _ = 1 * (b * e * hM) := by ring

public theorem OiPinStop : Parisi.oiPinStopStatement := by
  unfold Parisi.oiPinStopStatement
  intro hE hS hStop hB d L x A h D P B F N hSetup hh hpin
  obtain ⟨hR, -, -, hA, hD, hP, hsc⟩ := hSetup
  have hC : 0 < x.C := hR.1
  have hm4 : 4 ≤ x.m := hR.2.1.1
  obtain ⟨he0, hdisc, hMomAll⟩ := hS x.p d L hsc
  have hbP : 0 ≤ budget d P x.m := by
    unfold budget
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbb : budget d P x.m ≤ budget d (D+P) x.m :=
    (hB d x.C D P A x.m hC hD hP hA hm4).2.2.1
  have hW : Parisi.oiWitness F x.r x.m x.capN x.capV x.capR 1 (Parisi.oiEmpty d L) := by
    obtain ⟨hw, hms, hcm⟩ := (hE d L F x.r x.m x.capN x.capV x.capR).1
    exact ⟨hw, hms.trans zero_le_one, hcm.trans zero_le_one⟩
  show ∃ E : Expansion d L, Parisi.oiWitness F x.r x.m x.capN x.capV x.capR 1 E ∧
    ∀ i, |Parisi.oiValue (Parisi.oiPZ x.p B F) h N i - E.pinnedAt x.p i B F| ≤
      1 * Parisi.oiPLoss x D P i
  refine ⟨Parisi.oiEmpty d L, hW, fun i => ?_⟩
  have hz : (Parisi.oiEmpty d L).pinnedAt x.p i B F = 0 :=
    (hE d L F x.r x.m x.capN x.capV x.capR).2 x.p i B
  rw [hz, sub_zero]
  show |Parisi.oiDiscount d h * N.pin x.p i B F| ≤
    1 * (budget d (D+P) x.m * eta d * hMoment x.p d L i x.m)
  have hstop : Parisi.oiDiscount d h * (2 * eta d) ^ len N.chain ≤
      eta d * Real.rpow d.val (-(x.m:ℝ)) :=
    hStop d hsc x.m h (len N.chain) hm4 hh
  exact pinStop_chain _ _ _ _ _ _ _ _ (hdisc h).1 hbP hbb he0 (hMomAll i x.m).2
    (hpin i) hstop (hMomAll i x.m).1

end Parisi.OddIteration.Proofs
