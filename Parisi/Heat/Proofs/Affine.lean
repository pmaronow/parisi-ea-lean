module
public import Parisi.Heat.Statements.Path
import all Parisi.Vendor.Spin.SpinGlassOrder.AffineVarianceCalculus

namespace Parisi.Heat.Proofs

open Set

private theorem mix_eq_affineVariances {I : Type} (v w : I → ℝ) (y : ℝ) :
    mix v w y = SpinGlass.affineVariances v (fun i => w i - v i) y := by
  funext i
  simp only [mix, SpinGlass.affineVariances]
  ring

private theorem segment_mem_orthant {I : Type} (v w : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    SpinGlass.affineVariances v (fun i => w i - v i) y ∈ SpinGlass.varianceDomain I := by
  intro i
  show 0 ≤ v i + y * (w i - v i)
  have h1 : 0 ≤ 1 - y := sub_nonneg.2 hy.2
  nlinarith [hv i, hw i, hy.1, h1, mul_nonneg h1 (hv i), mul_nonneg hy.1 (hw i)]

public theorem Affine : Parisi.Heat.AffineStatement := by
  intro I _ _ F P hP hc v w hv hw s hs

  have key := SpinGlass.affine_hasDerivWithinAt_of_partials (f := F) (p := P) (by
      intro q hq i
      convert hP q hq i using 3
      congr
      funext a b
      exact Subsingleton.elim _ _) hc v (fun i => w i - v i)
    hs (fun y hy => segment_mem_orthant v w hv hw hy)
  simp only [← mix_eq_affineVariances] at key
  exact key

end Parisi.Heat.Proofs
