module
public import Parisi.LocalChain.Statements.Package
public import Parisi.LocalChain.Assembly.Forms
public import Parisi.LocalChain.Assembly.Norm
public import Parisi.LocalChain.Assembly.Algebra
public import Parisi.LocalChain.Assembly.Rows
public import Parisi.LocalChain.Assembly.Offset
public import Parisi.LocalChain.Assembly.Odd
public import Parisi.LocalChain.Assembly.High
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts Spatial

theorem LCPositiveWidthObstruction : LCPositiveWidthObstructionStatement := by
  intro d L s h
  obtain ⟨v, hv, hv'⟩ := h
  exact Nat.not_succ_le_zero 0 (hv.trans hv')

theorem LCColumnBounds_of_leaves (h : LCNormLeavesStatement) (tp : TorusProfileStatement)
    (convF : LCConvolutionStatement) : LCColumnBoundsStatement := by
  obtain ⟨actM, _, ident, dual, _, _, _, k, rows, _, action, square, rowScalar, removed, _⟩ := h
  have factor : LCNormFactorStatement := LCNormFactor_of_projection (LCNormRowMul_of_dual actM dual)
    (LCNormShiftOp_of_square action square) (LCNormShiftRow_of_square ident square rowScalar)
    k rows removed
  intro d L sp s x
  have ht := tp ⟨1, 1, one_pos, one_pos⟩ d L
  have hf := factor sp ht.1 (fun y => (ht.2.2.1 y).1) (fun y => (ht.2.2.1 y).2.2.1) s
  have symmT := (convF s true (fun _ => sp)).1
  have symmF := (convF s false (fun _ => sp)).1
  constructor
  · calc
      _ = ∑ y, |convolve s true x y| :=
        Finset.sum_congr rfl (fun y _ => congrArg abs (symmT y x))
      _ ≤ 2 := hf.2.2.2 x
  · have heq : (fun y => convolve s true y x - convolve s false y x) =
        (convolve s true - convolve s false) x := by
      funext y
      exact congrArg₂ (· - ·) (symmT y x) (symmF y x)
    rw [heq]
    exact hf.2.2.1.2 x

theorem LCHighField_of_average (avg : LCHighAverageStatement) : LCHighFieldStatement := by
  intro d L p i sm s a b hab
  let S : Shift d L := ⟨0, s, a, b⟩
  have heq : S.field = highField s a b := by
    funext σ x
    simp only [Shift.field, S, add_zero]
  refine ⟨?_, sm.2.2 s⟩
  rw [← heq]
  exact avg p i S (sm.2.1 s a b hab).1

theorem LCBlueprint_of_leaves (h : LCPackageLeavesStatement)
    (sp : TorusSpectrumStatement) (sm : SpectralMomentsStatement)
    (aux : AuxKernelStatement) (geo : GeometryStatement) (rep : ReplicasStatement)
    (tp : TorusProfileStatement) : LCBlueprintStatement := by
  obtain ⟨forms, norms, algebra, rows, offset, odd, high⟩ := h
  have f := LCForms_of_leaves forms geo
  have z := LCNorm_of_leaves norms sp tp f.1
  have a := LCAlgebra_of_leaves algebra f norms geo
  have b : LCNormRangeStatement := LCNormRange_of_leaves norms tp
  exact ⟨f, z, a, LCRows_of_leaves rows f a.1 geo tp,
    LCPositiveWidthObstruction, LCColumnBounds_of_leaves norms tp a.2.1,
    LCHighField_of_average high.2.2.2.1.2.2.1,
    LCOffsetOutput_of_leaves offset f a norms.2.1 b z sp,
    LCOdd_of_leaves odd geo, LCHigh_of_leaves high sp sm aux geo rep⟩

theorem LocalChain_of_blueprint (h : LCBlueprintStatement) : LocalChainStatement := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, chain⟩, odd, high⟩ := h
  exact ⟨odd, chain, high⟩

theorem LocalChainPackage_of_leaves (h : LCPackageLeavesStatement) :
    LocalChainPackageStatement := by
  intro sp sm aux geo rep tp
  exact LocalChain_of_blueprint (LCBlueprint_of_leaves h sp sm aux geo rep tp)

end Parisi
