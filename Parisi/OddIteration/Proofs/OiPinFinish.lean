module
public import Parisi.OddIteration.Statements.Pinned

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

public theorem OiPinFinish : Parisi.oiPinFinishStatement := by
  intro hPin hBud hSigns d L x A D P B F z setup hext hz
  obtain ⟨⟨hC, -⟩, -, -, -, hD, hP, hd⟩ := setup
  have hG := hPin d x.C A x.m B.card x.n x.v x.R hC hext
  obtain ⟨⟨hA, hm, -⟩, -⟩ := hext
  obtain ⟨hB1, -, -, hprod⟩ := hBud d x.C D P A x.m hC hD hP hA hm
  have hs := hSigns x.p d L hd
  have hbp : 0 ≤ budget d (oiPinExp x.C A) x.m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hBd : 0 ≤ budget d (D+P) x.m := by linarith
  have hcle : oiG x.C x.m x.n x.v B.card ≤ budget d (oiOut x.C D P A) x.m := by
    rw [← hprod]
    exact hG.trans (le_mul_of_one_le_right hbp hB1)
  obtain ⟨E, hw, hf⟩ := hz
  unfold oiWitness at hw
  have hf' : ∀ j : System, |z j - E.pinnedAt x.p j B F| ≤
      oiG x.C x.m x.n x.v B.card * (budget d (D+P) x.m * eta d * hMoment x.p d L j x.m) := hf
  refine ⟨E, ?_, ?_⟩
  · unfold oiWitness
    exact ⟨hw.1, hw.2.1.trans hcle, hw.2.2.trans hcle⟩
  · intro i
    have hX : 0 ≤ budget d (D+P) x.m * eta d * hMoment x.p d L i x.m :=
      mul_nonneg (mul_nonneg hBd hs.1) (hs.2.2 i x.m).2
    calc |z i - E.pinnedAt x.p i B F|
        ≤ oiG x.C x.m x.n x.v B.card * (budget d (D+P) x.m * eta d * hMoment x.p d L i x.m) :=
          hf' i
      _ ≤ budget d (oiPinExp x.C A) x.m * (budget d (D+P) x.m * eta d * hMoment x.p d L i x.m) :=
          mul_le_mul_of_nonneg_right hG hX
      _ = budget d (oiOut x.C D P A) x.m * eta d * hMoment x.p d L i x.m := by
          rw [← hprod]
          ring

end Parisi.OddIteration.Proofs
