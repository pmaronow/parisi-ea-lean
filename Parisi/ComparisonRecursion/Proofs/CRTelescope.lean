module
public import Parisi.ComparisonRecursion.Statements.Telescope

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial Parisi.Contracts

private theorem crTelescope_induction
    (hMatch : Parisi.CRMatchStatement) (hMove : Parisi.CRMoveBuildStatement)
    (hSwap : Parisi.CRSwapSitesStatement) (hGeom : GeometryStatement)
    (p : Parameters) (d : Dim) (L : Side) (B W : Finset (Torus d L))
    (m₀ n₀ n v R : ℕ) (Y : ℝ) (hnm : n ≤ m₀) (hvn : v ≤ n₀)
    (hfp : starFootprint m₀ n₀ B W) (href : referenceBound p m₀ B W (smallError d))
    (hinc : crIncrements p B n v R Y) :
    ∀ (k : ℕ) (Z : Finset (Torus d L)) (F : Test d L), (Z \ W).card = k →
      UnitTest F → AtSites n Z F → Z.card ≤ v → (∀ x ∈ Z, radius x ≤ R) →
      Disjoint Z B → |crDiff p B F| ≤ smallError d + ((Z \ W).card : ℝ) * Y := by
  intro k
  induction k with
  | zero =>
    intro Z F hk hF hA _ _ _
    have hsub : Z ⊆ W := by
      intro x hx
      by_contra hxW
      have hmem : x ∈ Z \ W := Finset.mem_sdiff.mpr ⟨hx, hxW⟩
      have hpos : 0 < (Z \ W).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    have hA' : AtSites m₀ W F := by
      intro σ τ hστ
      apply hA
      intro i hi x hx
      exact hστ i (lt_of_lt_of_le hi hnm) x (hsub hx)
    have hbd : |expect p .original B F - expect p .auxiliary B F| ≤ smallError d :=
      href F hF hA'
    simp only [hk, Nat.cast_zero, zero_mul, add_zero]
    exact hbd
  | succ k ih =>
    intro Z F hk hF hA hcard hrad hdisj
    have hnot : ¬ Z ⊆ W := by
      intro hsub
      have hempty : Z \ W = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
      rw [hempty, Finset.card_empty] at hk
      omega
    have hZW : Z.card ≤ W.card := by
      have hWc : W.card = n₀ := hfp.1
      rw [hWc]
      exact le_trans hcard hvn
    obtain ⟨b, w', hbZ, hbW, hw'W, hw'Z, hcardEq, hdec⟩ := hMatch d L Z W hZW hnot
    obtain ⟨hmove, hdisj', hrad'⟩ := hMove hGeom d L B W Z m₀ n₀ R b w' hfp hdisj hrad hbZ hw'W hw'Z
    obtain ⟨hUnitG, hAtG⟩ := hSwap d L Z n b w' F hw'Z hF hA

    have hinc' : |crDiff p B (swapTest b w' F) - crDiff p B F| ≤ Y := by
      have hs : b + (w' - b) = w' := by abel
      have hadm : AdmissibleTest n v R F := ⟨hF, Z, hcard, hrad, hA⟩
      have h := hinc b (w' - b) F hmove hadm
      rw [hs] at h
      exact h
    have hk' : ((insert w' (Z.erase b)) \ W).card = k := by omega
    have hcardZ' : (insert w' (Z.erase b)).card ≤ v := by
      rw [hcardEq]
      exact hcard
    have ih' := ih (insert w' (Z.erase b)) (swapTest b w' F) hk' hUnitG hAtG hcardZ' hrad' hdisj'
    have hcast : ((Z \ W).card : ℝ) = ((insert w' (Z.erase b) \ W).card : ℝ) + 1 := by
      exact_mod_cast hdec.symm
    have h3 : |crDiff p B F - crDiff p B (swapTest b w' F)| ≤ Y := by
      rw [abs_sub_comm]
      exact hinc'
    have h4 := abs_sub_abs_le_abs_sub (crDiff p B F) (crDiff p B (swapTest b w' F))
    have h5 : |crDiff p B F| ≤ |crDiff p B (swapTest b w' F)| + Y := by
      linarith
    rw [hcast, add_mul, one_mul]
    linarith

public theorem CRTelescope : Parisi.CRTelescopeStatement := by
  unfold Parisi.CRTelescopeStatement
  intro hMatch hMove hSwap hGeom p d L B W m₀ n₀ n v R Y hnm hvn hfp href hinc Z F hF hA hcard hrad hdisj
  exact crTelescope_induction hMatch hMove hSwap hGeom p d L B W m₀ n₀ n v R Y hnm hvn hfp href hinc
    _ Z F rfl hF hA hcard hrad hdisj

end Parisi.ComparisonRecursion.Proofs
