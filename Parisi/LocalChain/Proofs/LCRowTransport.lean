module
public import Parisi.LocalChain.Statements.Rows

namespace Parisi.LocalChain.Proofs

open Parisi

private theorem reindex_addLeft {d : Dim} {L : Side} (g : Torus d L → ℝ) (x : Torus d L) :
    ∑ y, g y = ∑ z, g (x + z) :=
  (Equiv.sum_comp (Equiv.addLeft x) g).symm

private theorem sum_identity_pair {d : Dim} {L : Side} (s x : Torus d L) (g : Torus d L → ℝ) :
    ∑ z, (Parisi.Spatial.identity d L 0 z - Parisi.Spatial.identity d L s z) * g (x + z) =
      g x - g (x + s) := by
  simp [sub_mul, Finset.sum_sub_distrib, Parisi.Spatial.identity, ite_mul, Finset.sum_ite_eq]

private theorem kernel_base {d : Dim} {L : Side}
    (htr : ∀ (x y z : Torus d L), torusK d L (x + z) (y + z) = torusK d L x y)
    (x z : Torus d L) : torusK d L x (x + z) = torusK d L 0 z := by
  have h := htr 0 z x
  rw [zero_add, add_comm z x] at h
  exact h

private theorem kernel_shift {d : Dim} {L : Side}
    (htr : ∀ (x y z : Torus d L), torusK d L (x + z) (y + z) = torusK d L x y)
    (x s z : Torus d L) : torusK d L (x + s) (x + z) = torusK d L s z := by
  have h := htr s z x
  rw [add_comm s x, add_comm z x] at h
  exact h

public theorem LCRowTransport : Parisi.LCRowTransportStatement := by
  intro hK d L s a b σ x
  have htr : ∀ (x y z : Torus d L), torusK d L (x + z) (y + z) = torusK d L x y :=
    (hK (d := d) (L := L)).2.1

  have e1 : ∑ y, torusK d L x y * u σ a b y = ∑ z, torusK d L 0 z * u σ a b (x + z) := by
    calc ∑ y, torusK d L x y * u σ a b y
        = ∑ z, torusK d L x (x + z) * u σ a b (x + z) :=
          reindex_addLeft (fun y => torusK d L x y * u σ a b y) x
      _ = ∑ z, torusK d L 0 z * u σ a b (x + z) :=
          Finset.sum_congr rfl fun z _ => by rw [kernel_base htr x z]
  have e2 : ∑ y, torusK d L (x + s) y * u σ a b y = ∑ z, torusK d L s z * u σ a b (x + z) := by
    calc ∑ y, torusK d L (x + s) y * u σ a b y
        = ∑ z, torusK d L (x + s) (x + z) * u σ a b (x + z) :=
          reindex_addLeft (fun y => torusK d L (x + s) y * u σ a b y) x
      _ = ∑ z, torusK d L s z * u σ a b (x + z) :=
          Finset.sum_congr rfl fun z _ => by rw [kernel_shift htr x s z]

  have hrow : Parisi.Spatial.row s a b σ x =
      (∑ y, torusK d L x y * u σ a b y) - (∑ y, torusK d L (x + s) y * u σ a b y) +
        torusK d L 0 s * (u σ a b x - u σ a b (x + s)) := rfl

  have hsplit : ∑ z, Parisi.lcRowCoeff s z * u σ a b (x + z) =
      ∑ z, (torusK d L 0 z * u σ a b (x + z) - torusK d L s z * u σ a b (x + z)) +
        torusK d L 0 s * ∑ z, ((Parisi.Spatial.identity d L 0 z - Parisi.Spatial.identity d L s z) *
          u σ a b (x + z)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Parisi.lcRowCoeff]
    ring
  rw [hsplit, Finset.sum_sub_distrib, sum_identity_pair s x (u σ a b), hrow, e1, e2]

public theorem _root_.Parisi.LCRowTransport : Parisi.LCRowTransportStatement :=
  Parisi.LocalChain.Proofs.LCRowTransport

end Parisi.LocalChain.Proofs
