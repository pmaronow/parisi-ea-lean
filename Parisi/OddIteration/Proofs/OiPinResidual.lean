module
public import Parisi.OddIteration.Statements.Pinned

namespace Parisi.OddIteration.Proofs

open Parisi Spatial

private theorem residual_eq_discount (p : Parameters) {d : Dim} {L : Side}
    (B : Finset (Torus d L)) (F : Form d L) (h : ℕ) (N : Node d L)
    (l : List (ℝ × Node d L)) :
    oiResidual (oiPZ p B F) h N l =
      fun i => oiDiscount d h * (N.pin p i B F - evalList l (fun M => M.pin p i B F)) := by
  funext i
  simp only [oiResidual, oiValue, oiSum, oiPZ, mul_sub]

private theorem cert_intro {d : Dim} {L : Side} (x : OiData d L) (D P : ℝ)
    (B : Finset (Torus d L)) (F : Form d L) (c : ℝ) (z : OiPair) (E : Expansion d L)
    (hW : oiWitness F x.r x.m x.capN x.capV x.capR c E)
    (hF : ∀ i, |z i - E.pinnedAt x.p i B F| ≤ c * oiPLoss x D P i) :
    oiCert x D P B F c z := by
  show ∃ E' : Expansion d L, oiWitness F x.r x.m x.capN x.capV x.capR c E' ∧
    ∀ i, |z i - E'.pinnedAt x.p i B F| ≤ c * oiPLoss x D P i
  exact ⟨E, hW, hF⟩

public theorem OiPinResidual : Parisi.oiPinResidualStatement := by
  intro hKeep hSigns hBudget hContract d L x A h D P B F N E hSetup hCost hStable hWit hStep
  obtain ⟨hReady, -, -, hA, hD, hP, hScal⟩ := hSetup
  have h4 : 4 ≤ x.m := hReady.2.1.1
  obtain ⟨heta, hq, hMo⟩ := hSigns x.p d L hScal
  obtain ⟨hq0, hq1⟩ := hq h
  have hM : ∀ i, 0 ≤ hMoment x.p d L i x.m := fun i => (hMo i x.m).2
  obtain ⟨hb1, hbmono, -, -⟩ := hBudget d 1 D P A x.m one_pos hD hP hA h4
  have hb0 : 0 ≤ budget d (D+P) x.m := by linarith
  have hc0 : 0 ≤ x.cost B.card := by linarith [hCost]
  have hres := residual_eq_discount x.p B F h N E.children
  have hpre : oiCert x D P B F (x.cost B.card)
      (fun i => N.pin x.p i B F - evalList E.children (fun M => M.pin x.p i B F)) := by
    apply cert_intro x D P B F _ _ (oiKeep E) hWit
    intro i
    have hkey : E.pinnedAt x.p i B F =
        evalList E.children (fun M => M.pin x.p i B F) + (oiKeep E).pinnedAt x.p i B F :=
      hKeep x.p d L i B F E
    have hdiff : N.pin x.p i B F - evalList E.children (fun M => M.pin x.p i B F)
        - (oiKeep E).pinnedAt x.p i B F = N.pin x.p i B F - E.pinnedAt x.p i B F := by
      rw [hkey]; ring
    have hX : 0 ≤ budget d (D+P) x.m * eta d * hMoment x.p d L i x.m :=
      mul_nonneg (mul_nonneg hb0 heta) (hM i)
    have hbudget : budget d D x.m * eta d * hMoment x.p d L i x.m ≤
        budget d (D+P) x.m * eta d * hMoment x.p d L i x.m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbmono heta) (hM i)
    have hcost : budget d (D+P) x.m * eta d * hMoment x.p d L i x.m ≤
        x.cost B.card * (budget d (D+P) x.m * eta d * hMoment x.p d L i x.m) :=
      le_mul_of_one_le_left hX hCost
    have hi : |N.pin x.p i B F - evalList E.children (fun M => M.pin x.p i B F)
        - (oiKeep E).pinnedAt x.p i B F| ≤
        x.cost B.card * (budget d (D+P) x.m * eta d * hMoment x.p d L i x.m) := by
      rw [hdiff]
      exact le_trans (le_trans (hStep i) hbudget) hcost
    exact hi
  have hdisc := hContract (oiCert x D P B F) (x.cost B.card) (oiDiscount d h) _ hStable
    hc0 hq0 hq1 hpre
  rw [hres]
  exact hdisc

end Parisi.OddIteration.Proofs
