module
public import Parisi.WindowTransfer.Statements.Limit
public import Parisi.WindowTransfer.Statements.Bound

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts Main

theorem wtSelectedLocal_of_uniform (hu : UniformLimitsStatement) : WTSelectedLocalStatement := by
  intro p Λ h k n f L x
  let g : C(Block 1 n, ℝ) := ⟨fun B => f fun _ => B, by fun_prop⟩
  let I := fun d : Dim => Σ l : Side, Torus d l
  let r := fun (d : Dim) (i : I d) =>
    average (finite p d i.1) (fun σ => g (block n (window (neighbors i.2) σ)))
  let z := ∫ R, g (block n R) ∂Λ.toMeasure
  have hI : ∀ᶠ d in atTop, Nonempty (I d) :=
    Eventually.of_forall fun d => ⟨⟨L d, x d⟩⟩
  have hU : UniformLimit r z := fun ε hε =>
    (h n g ε hε).mono fun _ hd i => hd i.1 i.2
  exact (hu.1 I r z hI).mp hU (fun d => r d ⟨L d, x d⟩)
    (Eventually.of_forall fun d => ⟨⟨L d, x d⟩, rfl⟩)

theorem wtSumLimit : WTSumLimitStatement := by
  intro p k n L A x h
  let e := fun (s : Fin k × Fin n × Fin n) (d : Dim) =>
    centerError p (A d s.1) (x d) s.2.1.val s.2.2.val
  have he : ∀ s, Tendsto (e s) atTop (𝓝 0) :=
    fun s => h s.1 s.2.1.val s.2.2.val
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (f := e) (a := fun _ => (0 : ℝ)) Finset.univ (fun s _ => he s))

theorem wtBlockLimit_of_comparison (hc : WTComparisonLimitStatement) (hb : WTBlockBoundStatement)
    (hl : WTSelectedLocalStatement) (hs : WTSumLimitStatement) : WTBlockLimitStatement := by
  intro p Λ h k L A hA n f
  obtain ⟨x, hx⟩ := hA
  refine hc _ _ _ _ (hl p Λ h k n f L x) (hs p k n L A x hx) ?_
  intro ε hε
  obtain ⟨C, hC, H⟩ := hb k n f ε hε
  exact ⟨C, hC, fun d => H p d (L d) (A d) (x d)⟩

end Parisi
