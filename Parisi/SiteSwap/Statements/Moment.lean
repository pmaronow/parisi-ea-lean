module
public import Parisi.SiteSwap.Statements.Sampling
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Spatial Contracts

def siteSwapShiftRowStatement : Prop :=
  ∀ (d : Dim) (L : Side), (∀ u v z : Torus d L, torusDist (u+z) (v+z) = torusDist u v) →
    ∀ (x s : Torus d L) (σ : Config d L),
      siteSwapAbsRow 0 s 0 1 (fun a => σ a ∘ Equiv.addRight x) =
        siteSwapAbsRow x s 0 1 σ

def siteSwapTranslateStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ x s : Torus d L, expect p .original ∅ (siteSwapAbsRow x s 0 1) =
      expect p .original ∅ (siteSwapAbsRow 0 s 0 1)

def siteSwapJensenStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ s : Torus d L, expect p .original ∅ (siteSwapAbsRow 0 s 0 1) ^ 8 ≤
      rowMoment p .original 4 s

def siteSwapRangeStatement : Prop :=
  ∀ᶠ d : Dim in atTop, momentRange d 4

def siteSwapRootStatement : Prop :=
  ∀ C : ℝ, ∃ D : ℝ, 0 < D ∧ ∀ (d : Dim) (a : ℝ),
    a ^ 8 ≤ Real.exp (C * (↑(4 : ℕ) : ℝ)^5) *
      (1 + (↑(1 : ℕ) : ℝ))^(2*4) * Real.rpow d.val (-(↑(4 : ℕ) : ℝ)) →
    a ≤ D / Real.sqrt d.val

def siteSwapDecayStatement : Prop :=
  MomentBoundStatement → AuxKernelStatement → GeometryStatement → ReplicasStatement →
    ∀ p : Parameters, ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : Dim in atTop,
      ∀ (L : Side) (x s : Torus d L), s ≠ 0 → radius s = 1 →
        expect p .original ∅ (siteSwapAbsRow x s 0 1) ≤ D / Real.sqrt d.val

def siteSwapDisplacementStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (x y : Torus d L), torusDist x y = 1 →
    ∃ s : Torus d L, s ≠ 0 ∧ radius s = 1 ∧ x+s = y

end Parisi
