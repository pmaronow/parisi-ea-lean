module
public import Parisi.Concavity.Statements.Calculus
public import Parisi.Vendor.Spin.SpinGlassOrder.AffineVarianceCalculus

namespace Parisi.Concavity.Proofs

open Parisi Parisi.Local

private theorem ccSumElim_continuous (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) :
    Continuous (fun s : Edge V → ℝ => (Sum.elim h s : Features V → ℝ)) := by
  apply continuous_pi
  intro i
  rcases i with i | e
  · simp only [Sum.elim_inl]
    exact continuous_const
  · simp only [Sum.elim_inr]
    exact continuous_apply e

private theorem ccEdgeSlope_continuous (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ)
    (e : Edge V) :
    Continuous (fun s : Edge V → ℝ =>
      SpinGlass.monomialVarianceSlope (ccSites V) (Sum.elim h s) (Sum.inr e)) :=
  (SpinGlass.continuous_monomialVarianceSlope (ccSites V) (Sum.inr e)).comp
    (ccSumElim_continuous V h)

private theorem ccEdgeMoment_eq (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ)
    (s : Edge V → ℝ) (e : Edge V)
    (hs : SpinGlass.monomialVarianceSlope (ccSites V) (Sum.elim h s) (Sum.inr e) =
      (1 - edgeMoment h s e) / 2) :
    1 - 2 * SpinGlass.monomialVarianceSlope (ccSites V) (Sum.elim h s) (Sum.inr e) =
      edgeMoment h s e := by
  rw [hs]
  ring

public theorem CcContinuousAdapter : Parisi.CcContinuousAdapterStatement := by
  intro hslope V _ _ h _ e
  have hc : Continuous (fun s : Edge V → ℝ =>
      1 - 2 * SpinGlass.monomialVarianceSlope (ccSites V) (Sum.elim h s) (Sum.inr e)) :=
    continuous_const.sub (continuous_const.mul (ccEdgeSlope_continuous V h e))
  exact (hc.congr fun s => ccEdgeMoment_eq V h s e (hslope V h s e).2).continuousOn

end Parisi.Concavity.Proofs
