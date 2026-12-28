module
public import Parisi.WindowTransfer.Statements.Bound

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts Main

theorem wtBlockMajorant_of_radius (hr : WTBlockRadiusStatement) (hc : WTCompactTestStatement) :
    WTBlockMajorantStatement := by
  intro k n f ε hε
  obtain ⟨C, hC, h⟩ := hc _ f ε hε
  refine ⟨C, hC, fun Y Z => h Y Z _ ?_ (hr k n Y Z)⟩
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem wtBlockIntegral_of_majorant (hM : WTBlockMajorantStatement) (hi : WTIntegrateStatement) :
    WTBlockIntegralStatement := by
  intro k n f ε hε
  obtain ⟨C, hC, h⟩ := hM k n f ε hε
  refine ⟨C, hC, fun μ => ?_⟩
  exact hi _ μ (Fin k × Fin n × Fin n) (wtRead n Fin.succ f)
    (wtRead n (fun _ => 0) f) wtSqTest ε C
    (fun R => h (fun l => block n (R l.succ)) (fun _ => block n (R 0)))

theorem wtBlockBound_of_integral (hi : WTBlockIntegralStatement) (ho : WTReadoutStatement)
    (hr : ReplicasStatement) : WTBlockBoundStatement := by
  intro k n f ε hε
  obtain ⟨C, hC, H⟩ := hi k n f ε hε
  refine ⟨C, hC, ?_⟩
  intro p d L A x
  let B : Fin (k+1) → Window (Torus d L) :=
    Fin.cons (α := fun _ => Window (Torus d L)) (neighbors x) A
  have hb := hr.2.2.2.2.1 _ _ B (finite p d L)
  let μ : Law (Fin (k+1) → Arr) := ⟨windowJoint B (finite p d L), hb.1⟩
  obtain ⟨ha, hx, hs⟩ := ho k n p d L A x f μ (fun g => (hb.2 g).2)
  have h := H μ
  rw [ha, hx, Finset.sum_congr rfl (fun s _ => hs s)] at h
  exact h

end Parisi
