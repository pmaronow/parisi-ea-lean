module
public import Parisi.PeriodicApproximation.Statements.Projection

namespace Parisi.PeriodicApproximation.Proofs

open Parisi

private theorem window_subset_unionOf_aux {d : Dim} {k : ℕ} (A : Fin k → Window (Lattice d))
    (i : Fin k) :
    (((A i).val : Finset (Lattice d)) : Set (Lattice d)) ⊆
      ((unionOf A : Finset (Lattice d)) : Set (Lattice d)) := by
  intro x hx
  have hx' : x ∈ (A i).val := Finset.mem_coe.mp hx
  unfold unionOf
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx'⟩)

private theorem injOn_window_aux {d : Dim} {L : Side} {k : ℕ} (A : Fin k → Window (Lattice d))
    (hA : Set.InjOn (reduceSide L) (unionOf A : Set (Lattice d))) (i : Fin k) :
    Set.InjOn (reduceSide L) (((A i).val : Finset (Lattice d)) : Set (Lattice d)) :=
  Set.InjOn.mono (window_subset_unionOf_aux A i) hA

private theorem projectWindow_card_aux {d : Dim} {L : Side} (A : Window (Lattice d))
    (h : Set.InjOn (reduceSide L) ((A.val : Finset (Lattice d)) : Set (Lattice d))) :
    (projectWindow L A).val.card = A.val.card := by
  rw [show (projectWindow L A).val = A.val.image (reduceSide L) from rfl]
  exact Finset.card_image_of_injOn h

private theorem projectWindow_sum_aux {d : Dim} {L : Side} (A : Window (Lattice d))
    (h : Set.InjOn (reduceSide L) ((A.val : Finset (Lattice d)) : Set (Lattice d)))
    (σ : ℕ → Spin (Torus d L)) (i j : ℕ) :
    (∑ y ∈ (projectWindow L A).val, Parisi.sign (σ i y) * Parisi.sign (σ j y)) =
      ∑ x ∈ A.val, Parisi.sign (σ i (reduceSide L x)) *
        Parisi.sign (σ j (reduceSide L x)) := by
  rw [show (projectWindow L A).val = A.val.image (reduceSide L) from rfl]
  exact Finset.sum_image h

private theorem window_paRepeatAll_aux {d : Dim} {L : Side} (A : Window (Lattice d))
    (h : Set.InjOn (reduceSide L) ((A.val : Finset (Lattice d)) : Set (Lattice d)))
    (σ : ℕ → Spin (Torus d L)) :
    window A (paRepeatAll L σ) = window (projectWindow L A) σ := by
  funext i j
  unfold window
  rw [projectWindow_card_aux A h, projectWindow_sum_aux A h σ i j]
  rfl

public theorem PaWindowImage : Parisi.PaWindowImageStatement := by
  unfold Parisi.PaWindowImageStatement
  intro d L k A hA i
  have hI := injOn_window_aux A hA i
  exact ⟨projectWindow_card_aux (A i) hI, fun σ => window_paRepeatAll_aux (A i) hI σ⟩

end Parisi.PeriodicApproximation.Proofs
