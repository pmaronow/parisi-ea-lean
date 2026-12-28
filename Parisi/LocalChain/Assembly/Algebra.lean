module
public import Parisi.LocalChain.Statements.Algebra

public section
namespace Parisi
open Spatial Contracts

theorem LCTrim_of_strip (left : LCStripStatement) (right : LCStripRightStatement) :
    LCTrimStatement := by
  intro d L sp J r n R ok
  obtain ⟨A, K, ha, ea, hk, sk, lk, wk, _, _, leftEq⟩ := left J r n R ok
  obtain ⟨B, M, hb, eb, hm, sm, em, lm, wm, rightEq⟩ := right sp K r n R hk sk
  refine ⟨A, B, M, ha, ea, hb, eb, hm, sm, em, lm.trans lk, ?_, ?_⟩
  · rw [Nat.add_assoc, wm, wk]
  · intro σ q x y
    rw [leftEq, rightEq, mul_assoc]

theorem LCAlgebra_of_leaves (h : LCAlgebraLeavesStatement) (f : LCFormsStatement)
    (norm : LCNormLeavesStatement) (geo : GeometryStatement) : LCAlgebraStatement := by
  obtain ⟨kernel, cov, convS, diffS, lowS, splitS, formR, factorR, reflectS, shape,
    app, revS, oddS, merge, leftS, rightS, absorb⟩ := h
  obtain ⟨_, _, _, _, sums, _, _, _, _, _, _, _, small⟩ := f
  obtain ⟨actM, diagM, _, _, _, _, _, _, _, _, shift, _⟩ := norm
  have k : LCKernelStatement := kernel geo
  have convF : LCConvolutionStatement := convS k cov
  have lowF : LCLowStatement := lowS actM shift k (diffS k)
  have reflF : LCReflectStatement := reflectS (factorR convF formR) cov
  have revF : LCReverseStatement := revS app convF
  have strip : LCStripStatement := leftS diagM sums small
  have trim : LCTrimStatement := LCTrim_of_strip strip (rightS strip shape revF)
  exact ⟨k, convF, lowF, splitS lowF shift, reflF, shape, app, revF, oddS reflF formR shape,
    merge shape app diagM sums small, trim, absorb trim small sums⟩

end Parisi
