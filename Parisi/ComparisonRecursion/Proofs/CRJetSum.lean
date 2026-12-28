module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial Parisi.Contracts

variable {d : Dim} {L : Side}

private theorem first_smul {n : ℕ} (a : ℝ) {F : Test d L} (hF : First n F) :
    First n (fun σ => a * F σ) := by
  intro σ τ h
  show a * F σ = a * F τ
  rw [hF σ τ h]

private theorem jet_succ_eq (hw : CRWords) (p : Parameters) (n j : ℕ)
    (b s : Torus d L) (F : Test d L) :
    crJet p n b s F (j+1) = fun σ =>
      ∑ z ∈ crPairs (n+2*j+2), crCoeff p (n+2*j) z * crTerm p n j b s F z σ := by
  funext σ
  have hs : p.t * score (n+2*j) b s σ =
      ∑ z ∈ crPairs (n+2*j+2), crCoeff p (n+2*j) z *
        (phiDiff s z.2 z.1 σ b * row s z.2 z.1 σ b) :=
    hw.scoreId hw.pairs p d L (n+2*j) b s σ
  calc crJet p n b s F (j+1) σ
      = crJet p n b s F j σ * (p.t * score (n+2*j) b s σ) := by
        show p.t * (crJet p n b s F j σ * score (n+2*j) b s σ) = _
        ring
    _ = crJet p n b s F j σ * ∑ z ∈ crPairs (n+2*j+2), crCoeff p (n+2*j) z *
          (phiDiff s z.2 z.1 σ b * row s z.2 z.1 σ b) := by
        rw [hs]
    _ = ∑ z ∈ crPairs (n+2*j+2), crCoeff p (n+2*j) z * crTerm p n j b s F z σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        simp only [crTerm]
        ring

private theorem expect_pair_sum (p : Parameters) (d : Dim) (L : Side)
    (hb : CRBase p d L) (B : Finset (Torus d L))
    (k : ℕ) (I : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (T : ℕ × ℕ → Test d L)
    (hT : ∀ z ∈ I, First k (T z)) (i : System) :
    expect p i B (fun σ => ∑ z ∈ I, c z * T z σ) =
      ∑ z ∈ I, c z * expect p i B (T z) := by
  have hE : CRLaw (expect p i B) := hb.laws (torusK d L) i B
  refine (hE.sum (ℕ × ℕ) I k (fun z σ => c z * T z σ)
    (fun z hz => first_smul (c z) (hT z hz))).trans ?_
  refine Finset.sum_congr rfl (fun z hz => ?_)
  exact hE.scale k (c z) (T z) (hT z hz)

public theorem CRJetSum : Parisi.CRJetSumStatement := by
  intro hw p d L B hb b s n j k F hF
  have hw' : CRWords := hw
  have hfun := jet_succ_eq (d := d) (L := L) hw' p n j b s F
  have hexp : ∀ i : System, expect p i B (crJet p n b s F (j+1)) =
      ∑ z ∈ crPairs (n+2*j+2), crCoeff p (n+2*j) z * expect p i B (crTerm p n j b s F z) := by
    intro i
    rw [hfun]
    exact expect_pair_sum p d L hb B k (crPairs (n+2*j+2)) (fun z => crCoeff p (n+2*j) z)
      (fun z => crTerm p n j b s F z) hF i
  unfold crDiff
  rw [hexp .original, hexp .auxiliary, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

end Parisi.ComparisonRecursion.Proofs
