module
public import Parisi.AuxPath.Statements.Sampling

public section
open MeasureTheory
namespace Parisi
open Spatial AuxPath

theorem auxPathSampling_of_leaves
    (hspin : auxPathSampSpinStatement) (hgr : auxPathSampGrowthStatement)
    (henv : auxPathSampEnvelopeStatement) (halign : auxPathSampAlignStatement)
    (hmark : auxPathSampMarkedStatement) (hmeas : auxPathSampMeasStatement)
    (hunit : auxPathSampUnitStatement) (hfub : auxPathSampFubiniStatement) :
    auxPathSamplingStatement := by
  intro haux hcas hG hip hwalk havg p d L ha s _hs F hm hb
  have hok : testOK F 1 := ⟨zero_le_one, hm, hb⟩
  have hs (z : Noise (Torus d L)) : allowed (F z) 1 :=
    ⟨zero_le_one, hm.comp measurable_prodMk_left, hb z⟩
  let H := profileEnergy p (torusK d L)
  have htree (z : Noise (Torus d L)) (t : ℝ) :=
    hmark halign hcas d L (haux p d L).2.2.1 (H z) s (F z) t
      (henv hspin hgr hG d L (H z) s (F z) (hs z) t)
  have hbound (z : Noise (Torus d L)) : ∀ᵐ τ ∂treeLaw d L, |sampObservable p s F (z,τ)| ≤ 1 :=
    (htree z 0).1.mono fun τ hτ => (hunit d L (H z) s (F z) (hs z) τ hτ.1 hτ.2).2
  have houter := hfub p d L s F (hmeas p d L s F hok) hbound
  have hinner (z : Noise (Torus d L)) :
      (∫ τ, sampObservable p s F (z,τ) ∂treeLaw d L) = walk (H z) s (depth d) 0 (F z) := by
    have hcurve : (fun t => ∫ τ, sampLog (H z) s (F z) t τ ∂treeLaw d L) =
        curve (H z) s 0 (F z) := funext fun t => (htree z t).2.2
    have hder := hip d L (H z) s (F z) (hs z).2.1 (hs z).2.2
    change (∫ τ, sampObservable p s F (z,τ) ∂treeLaw d L) =
      deriv (fun t => ∫ τ, sampLog (H z) s (F z) t τ ∂treeLaw d L) 0 at hder
    rw [hcurve] at hder
    exact hder.trans (hwalk d L ha (H z) s (depth d) le_rfl 0 (F z) 1 (hs z)).2.2
  have hsample : leafMean p s F = averaged p s F :=
    houter.2.trans (congrArg (fun f => ∫ z, f z ∂(iid (Features (Torus d L))).toMeasure)
      (funext hinner))
  exact hsample.trans ((havg p d L ha s).2 F 1 hok).2.symm

end Parisi
