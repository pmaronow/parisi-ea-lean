module
public import Parisi.LocalChain.Statements.High
public import Parisi.Spatial.Interface
import Mathlib.Tactic.Abel

public section
noncomputable section
open MeasureTheory Filter
namespace Parisi
open Spatial

theorem LCHighLaw_of_leaves (h : LCHighLawLeavesStatement) : LCHighLawStatement := by
  intro rep p d L i ha
  obtain ⟨cylinder, kernel, bind⟩ := h
  obtain ⟨hν, hG⟩ := kernel rep p d L i ha
  obtain ⟨hμ, hint⟩ := bind (ambient d L) (lcHighReplicas p d L i) hν hG
  refine ⟨_, hμ, ?_⟩
  intro n F hF
  obtain ⟨hmeas, hb⟩ := cylinder n F hF
  exact (hint F hmeas hb).2.2

theorem LCHighOdd_of_action (action : LCHighActionStatement) (reflect : LCHighReflectStatement)
    (commute : LCHighCommuteStatement) : LCHighOddStatement := by
  intro d L h S σ x
  have hp : IsProjection (high d L) := h.2.2.2.1
  let A := x + x + (S.b + S.b + S.s)
  obtain ⟨π, hπ, hP, hK⟩ := reflect hp A
  have hu : u (flipped σ A) S.a S.a' = (u σ S.a S.a') ∘ π := by
    funext y
    rw [Function.comp_apply, hπ]
    rfl
  have hk : act (torusK d L) (u σ S.a S.a' ∘ π) =
      act (torusK d L) (u σ S.a S.a') ∘ π := funext (action _ π hK (u σ S.a S.a'))
  have heq (τ : Config d L) : S.field τ x =
      diff S.s (act (high d L) (act (torusK d L) (u τ S.a S.a'))) (x + S.b) :=
    congrFun (commute _ hp S.s (act (torusK d L) (u τ S.a S.a'))) _
  have hx : π (x + S.b) = x + S.b + S.s := by
    rw [hπ]
    dsimp [A]
    abel
  have hy : π (x + S.b + S.s) = x + S.b := by
    rw [hπ]
    dsimp [A]
    abel
  change S.field (flipped σ A) x = -S.field σ x
  rw [heq, heq, hu, hk]
  unfold diff
  rw [action _ π hP, action _ π hP, hx, hy, neg_sub]

theorem LCHighPoint_of_swap (linear : LCHighLinearStatement) (swap : LCHighSwapStatement)
    (sq : LCHighSwapSqStatement) (spin : LCHighSpinStatement) : LCHighPointStatement := by
  intro d L S rowBound t x σ
  let c := lcHighMatrix S.s (x + S.b)
  let v := u σ S.a S.a'
  have heq (y : Torus d L) :
      S.field σ x - swapTest y (y+t) (fun τ => S.field τ x) σ =
        (c y - c (y+t)) * (v y - v (y+t)) := by
    change S.field σ x - S.field (fun a => σ a ∘ Equiv.swap y (y+t)) x = _
    rw [linear, linear]
    exact swap c v y (y+t)
  unfold lcHighChange
  simp_rw [heq]
  exact sq c v t (rho d L) (rowBound.2 (x + S.b)) (spin σ S.a S.a')

theorem LCHighShift_of_leaves (law : LCHighLawStatement) (action : LCHighActionStatement)
    (spin : LCHighSpinStatement) (h : LCHighShiftLeavesStatement) : LCHighShiftStatement := by
  obtain ⟨reflect, commute, avg, linear, swap, sq, first, oscMean⟩ := h
  have odd : LCHighOddStatement := LCHighOdd_of_action action reflect commute
  have point : LCHighPointStatement := LCHighPoint_of_swap linear swap sq spin
  intro rep p d L i ha sp sm S r n R hS
  obtain ⟨_, rfl, _, _, h1, h2, hne⟩ := hS
  obtain ⟨μ, hμ⟩ := law rep p d L i ha
  exact ⟨odd sp S, avg p i S (sm.2.1 S.s S.a S.a' hne).1,
    oscMean p i μ hμ S.field n _ (first S n h1 h2) (point S (sm.2.2 S.s))⟩

theorem LCHighEdgeNorm_of_isometry (action : LCHighActionStatement)
    (axisMove : LCHighAxisStatement) (translate : LCHighTranslateStatement)
    (first : LCHighPathFirstStatement) (edge : LCHighEdgeExpectStatement)
    (moment : LCHighLpMomentStatement) : LCHighEdgeNormStatement := by
  intro geo d L p i ha μ hμ m hm x y hxy
  obtain ⟨j, b, ht⟩ := translate geo x y hxy
  obtain ⟨π, hz, he, hi⟩ := axisMove geo (L := L) j b
  obtain ⟨τ, h0, h1, hiso⟩ := ht π hz he hi
  have hk : ∀ z w, torusK d L (τ z) (τ w) = torusK d L z w := by
    intro z w
    simp only [torusK, hiso]
  have hfirst := (first 0 (unit d L)).1
  have hpow := edge p i ha x y τ h0 h1 hiso (action _ τ hk) hfirst m
  rw [(moment p i μ hμ _ m (first x y).1 hm).2,
    (moment p i μ hμ _ m hfirst hm).2, hpow]

theorem LCHighRowNorm_of_edges (edges : LCHighEdgeNormStatement)
    (spin : LCHighSpinStatement) (first : LCHighPathFirstStatement)
    (correction : LCHighCorrectionStatement) (near : LCHighNearStatement)
    (walk : LCHighWalkStatement) (minkowski : LCHighMinkowskiStatement) :
    LCHighRowNormStatement := by
  intro geo d L p i ha μ hμ m hm s
  have edgeMem (x y : Torus d L) := (hμ.2 2 _ (first x y).1).2.1 (↑(2*m : ℕ))
  have close (t : Torus d L) :=
    near μ hμ.1 m (lcHighRow t) (lcHighEdge 0 t) (1 / (d.val : ℝ)) hm
      (one_div_nonneg.mpr (Nat.cast_nonneg _))
      ((hμ.2 2 _ (first t 0).2).2.1 _) (edgeMem 0 t)
      (fun σ => correction t σ (spin σ 0 1 0 t))
  obtain ⟨z, hz, heq⟩ := walk geo s
  refine (close s).1.trans (add_le_add ?_ le_rfl)
  rw [heq]
  refine minkowski μ m (radius s) _ (fun j => lcHighEdge (z j) (z (j+1))) hm
    (fun _ _ => edgeMem _ _) ?_
  intro j hj
  exact (edges geo p i ha μ hμ m hm _ _ (hz j hj)).le.trans (close (unit d L)).2

theorem LCHighPath_of_leaves (law : LCHighLawStatement) (action : LCHighActionStatement)
    (spin : LCHighSpinStatement) (h : LCHighPathLeavesStatement) : LCHighPathStatement := by
  obtain ⟨moment, axisMove, translate, first, edge, correction, near, walk, minkowski,
    root, finish⟩ := h
  have edges := LCHighEdgeNorm_of_isometry action axisMove translate first edge moment
  have rows := LCHighRowNorm_of_edges edges spin first correction near walk minkowski
  intro geo rep p d L i ha s _ m hm
  obtain ⟨μ, hμ⟩ := law rep p d L i ha
  have hpow (t : Torus d L) :
      lcHighLp μ m (lcHighRow t) ^ m = Real.sqrt (rowMoment p i m t) := by
    obtain ⟨ha₀, heq⟩ := moment p i μ hμ _ m (first t 0).2 hm
    rw [heq]
    exact root _ m ha₀ hm
  have hbound := finish d m (radius s) (lcHighLp μ m (lcHighRow s))
    (lcHighLp μ m (lcHighRow (unit d L))) lpNorm_nonneg lpNorm_nonneg
    (rows geo p i ha μ hμ m hm s)
  rw [hpow, hpow] at hbound
  exact hbound

theorem LCHigh_of_leaves (h : LCHighLeavesStatement) (sp : Contracts.TorusSpectrumStatement)
    (sm : Contracts.SpectralMomentsStatement) (aux : Contracts.AuxKernelStatement)
    (geo : Contracts.GeometryStatement) (rep : Contracts.ReplicasStatement) :
    LCHighStatement := by
  obtain ⟨hLaw, action, spin, hs, hp⟩ := h
  have law := LCHighLaw_of_leaves hLaw
  have shift := LCHighShift_of_leaves law action spin hs rep
  have path := LCHighPath_of_leaves law action spin hp geo rep
  intro p
  refine (sp.and (sm p)).mono ?_
  intro d hd L i
  exact ⟨shift p d L i (aux p d L) (hd.1 L) (hd.2 L i), path p d L i (aux p d L)⟩

end Parisi
