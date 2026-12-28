module
public import Parisi.Typical.Statements.Geometry

namespace Parisi.Typical.Proofs

open MeasureTheory Filter Topology
open Parisi Parisi.Typical

private theorem diagFun_continuous (c : ℝ) (a : ℕ) :
    Continuous (fun R : Overlaps c => |(R a a).val - 1|) := by
  have hentry : Continuous (fun R : Overlaps c => (R a a).val) :=
    continuous_subtype_val.comp ((continuous_apply a).comp (continuous_apply a))
  exact (hentry.sub continuous_const).abs

private theorem diagLoss_continuous (c : ℝ) (a : ℕ) :
    Continuous (diagLoss (c := c) a) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun R : Overlaps c => |(R a a).val - 1|, diagFun_continuous c a⟩ : C(Overlaps c, ℝ))

private theorem diagLoss_nonneg (c : ℝ) (a : ℕ) (P : Law (Overlaps c)) :
    0 ≤ diagLoss a P := by
  unfold diagLoss
  exact integral_nonneg fun R => abs_nonneg _

private theorem diagLoss_const (c : ℝ) (a : ℕ) (P : Law (Overlaps c)) (r : ℝ)
    (h : ∀ᵐ R ∂P.toMeasure, (R a a).val = r) :
    diagLoss a P = |r - 1| := by
  have hcongr : (fun R : Overlaps c => |(R a a).val - 1|) =ᵐ[P.toMeasure]
      (fun _ : Overlaps c => |r - 1|) := by
    filter_upwards [h] with R hR
    simp only [hR]
  unfold diagLoss
  rw [integral_congr_ae hcongr, integral_const]
  simp

public theorem TypicalDiagTest : Parisi.TypicalDiagTestStatement := by
  intro c a
  exact ⟨diagLoss_continuous c a, fun P => diagLoss_nonneg c a P,
    fun P r h => diagLoss_const c a P r h⟩

end Parisi.Typical.Proofs
