module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial Parisi.Contracts

private theorem crNormalize_scale_pos (p : Parameters) (n m j : ℕ) :
    0 < 2 * crM p n m ^ j := by
  have h1 : 0 < 1 + p.t := by linarith [p.ht]
  have h2 : 0 < (n:ℝ) + 4*m + 1 := by positivity
  have h3 : 0 < crM p n m := by
    unfold crM
    exact mul_pos (mul_pos (by norm_num) h1) (pow_pos h2 2)
  exact mul_pos (by norm_num) (pow_pos h3 j)

private theorem crNormalize_core (hw : Parisi.CRWords) (hgeo : GeometryStatement)
    (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (n v R m : ℕ) (b s : Torus d L) (F : Test d L) (j : ℕ)
    (hmove : CRMove B R b s) (hadm : AdmissibleTest n v R F) (hj : j+1 ≤ 2*m)
    (z : ℕ × ℕ) (hz : z ∈ crPairs (n+2*j+2)) :
    z.2 < n+4*m ∧ z.1 < n+4*m ∧ z.2 ≠ z.1 ∧
      ∃ G : Form d L, G.Small (n+4*m) (R+1) ∧ G.width ≤ v+6*m ∧
        ∀ σ, crJet p n b s F j σ * phiDiff s z.2 z.1 σ b =
          (2 * crM p n m ^ j) * G.value σ 0 := by

  obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hz
  obtain ⟨h1, _⟩ := Finset.mem_product.mp hprod
  have hz1 : z.1 < n+2*j+2 := Finset.mem_range.mp h1
  have hz1' : z.1 < n+4*m := by omega
  have hz2' : z.2 < n+4*m := by omega
  refine ⟨hz2', hz1', hlt.ne, ?_⟩

  have hjet := hw.jets p d L hgeo n v R m B b s F hmove hadm j (by omega)
  have hjet' := hw.pad d L (crJet p n b s F j) (n+2*j) (v+2*j) (R+1) (n+4*m) (v+2*j) (R+1)
    (crM p n m ^ j) (crM p n m ^ j) hjet (by omega) (le_refl _) (le_refl _) (le_refl _)

  obtain ⟨hphi, -⟩ := hw.phi d L (n+4*m) (R+1) z.2 z.1 b s hz2' hz1'
    (by have := hmove.rb; omega) (by have := hmove.rw; omega)

  have hmul := hw.mul d L (n+4*m) (v+2*j) 1 (R+1) (crJet p n b s F j)
    (fun σ => phiDiff s z.2 z.1 σ b) (crM p n m ^ j) 2 hjet' hphi

  have hfin := hw.pad d L (fun σ => crJet p n b s F j σ * phiDiff s z.2 z.1 σ b)
    (n+4*m) (v+2*j+1) (R+1) (n+4*m) (v+6*m) (R+1) (crM p n m ^ j * 2) (2 * crM p n m ^ j)
    hmul (le_refl _) (by omega) (le_refl _) (le_of_eq (mul_comm _ _))

  obtain ⟨G, hGs, hGw, hGeq⟩ := hw.normalize d L (n+4*m) (v+6*m) (R+1) (2 * crM p n m ^ j)
    (fun σ => crJet p n b s F j σ * phiDiff s z.2 z.1 σ b)
    (crNormalize_scale_pos p n m j) hfin
  exact ⟨G, hGs, hGw, hGeq⟩

public theorem CRNormalize : Parisi.CRNormalizeStatement := by
  unfold Parisi.CRNormalizeStatement
  intro hw p d L B c A K m n v R hcase b s F j hmove hadm hj z hz
  exact crNormalize_core hw hcase.data.geo p d L B n v R m b s F j hmove hadm hj z hz

end Parisi.ComparisonRecursion.Proofs
