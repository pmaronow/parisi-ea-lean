module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

open Parisi.Spatial Parisi.Contracts

private lemma first_smul {d : Dim} {L : Side} (k : ℕ) (c : ℝ) (F : Test d L)
    (hF : First k F) : First k (fun σ => c * F σ) := by
  intro σ τ h
  show c * F σ = c * F τ
  rw [hF σ τ h]

private lemma crM_nonneg (p : Parameters) (n m : ℕ) : 0 ≤ crM p n m := by
  unfold crM
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [p.ht])) (sq_nonneg _)

public theorem CRTermBuild : Parisi.CRTermBuildStatement := by
  intro hW hN hR
  have hW' : Parisi.CRWords := hW
  intro p d L B c A K m n v R hcase b s F j hmove hadm hj z hz
  obtain ⟨h2, h1, hne, G, hGs, hGw, hG⟩ :=
    hN hW p d L B c A K m n v R hcase b s F j hmove hadm hj z hz

  have hrow : crRep (n+4*m) 1 (R+1) 4 (fun σ => Spatial.row s z.2 z.1 σ b) :=
    hW'.rowRep d L hcase.data.geo (n+4*m) R z.2 z.1 B b s hmove h2 h1

  have hGrep : crRep (n+4*m) (v+6*m) (R+1) 1 (fun σ => G.value σ 0) := by
    unfold crRep
    exact ⟨G, hGs.1, hGw, hGs.2, fun σ => rfl⟩
  have hprod := hW'.mul d L (n+4*m) (v+6*m) 1 (R+1) (fun σ => G.value σ 0)
    (fun σ => Spatial.row s z.2 z.1 σ b) 1 4 hGrep hrow
  have hP : First (n+4*m) (fun σ => G.value σ 0 * Spatial.row s z.2 z.1 σ b) :=
    hW'.first d L (n+4*m) _ _ _ _ hprod

  have hfun : crTerm p n j b s F z =
      fun σ => (2 * crM p n m ^ j) * (G.value σ 0 * Spatial.row s z.2 z.1 σ b) := by
    funext σ
    show (crJet p n b s F j σ * phiDiff s z.2 z.1 σ b) * Spatial.row s z.2 z.1 σ b = _
    rw [hG σ]
    ring

  have hlin : crDiff p B (fun σ => (2 * crM p n m ^ j) * (G.value σ 0 * Spatial.row s z.2 z.1 σ b))
      = (2 * crM p n m ^ j) *
        crDiff p B (fun σ => G.value σ 0 * Spatial.row s z.2 z.1 σ b) := by
    have e1 : expect p .original B
        (fun σ => (2 * crM p n m ^ j) * (G.value σ 0 * Spatial.row s z.2 z.1 σ b)) =
        (2 * crM p n m ^ j) *
          expect p .original B (fun σ => G.value σ 0 * Spatial.row s z.2 z.1 σ b) :=
      (hcase.data.base.laws (torusK d L) .original B).scale (n+4*m)
        (2 * crM p n m ^ j) (fun σ => G.value σ 0 * Spatial.row s z.2 z.1 σ b) hP
    have e2 : expect p .auxiliary B
        (fun σ => (2 * crM p n m ^ j) * (G.value σ 0 * Spatial.row s z.2 z.1 σ b)) =
        (2 * crM p n m ^ j) *
          expect p .auxiliary B (fun σ => G.value σ 0 * Spatial.row s z.2 z.1 σ b) :=
      (hcase.data.base.laws (torusK d L) .auxiliary B).scale (n+4*m)
        (2 * crM p n m ^ j) (fun σ => G.value σ 0 * Spatial.row s z.2 z.1 σ b) hP
    unfold crDiff
    rw [e1, e2]
    ring

  have hR' := hR p d L B c A K m n v R hcase b s z.2 z.1 G hmove h2 h1 hne hGs hGw
  have hc0 : 0 ≤ 2 * crM p n m ^ j :=
    mul_nonneg (by norm_num) (pow_nonneg (crM_nonneg p n m) j)
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact first_smul (n+4*m) _ _ hP
  · rw [hfun, hlin, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hR' hc0

end Parisi.ComparisonRecursion.Proofs
