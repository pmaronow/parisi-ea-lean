module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open Parisi Parisi.PinRemoval

private theorem av_wsum {U I : Type} [Fintype U] [Fintype I] (p : U → ℝ) (r : I → ℝ)
    (g : I → U → ℝ) :
    av p (fun u => ∑ i, r i * g i u) = ∑ i, r i * av p (g i) := by
  unfold av
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  ring

private theorem wsum_sum_comm {I α : Type} [Fintype I] [Fintype α] (r : I → ℝ)
    (G : I → α → ℝ) :
    ∑ i, r i * ∑ a, G i a = ∑ a, ∑ i, r i * G i a := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem wsum_sum_sum_comm {I α β : Type} [Fintype I] [Fintype α] [Fintype β]
    (r : I → ℝ) (G : I → α → β → ℝ) :
    ∑ i, r i * ∑ a, ∑ b, G i a b = ∑ a, ∑ b, ∑ i, r i * G i a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

public theorem pinRemovalLinearity : Parisi.pinRemovalLinearityStatement := by
  unfold Parisi.pinRemovalLinearityStatement
  intro U I _ _ p C r n t
  dsimp only [coef]

  have h1 : ∑ i, r i * ∑ a, ∑ b, C i (t a) (t b) =
      ∑ a, ∑ b, ∑ i, r i * C i (t a) (t b) := wsum_sum_sum_comm r (fun i a b => C i (t a) (t b))
  have h2 : ∑ i, r i * ∑ a, av p (C i (t a)) =
      ∑ a, av p (fun u => ∑ i, r i * C i (t a) u) := by
    rw [wsum_sum_comm r (fun i a => av p (C i (t a)))]
    exact Finset.sum_congr rfl fun a _ => (av_wsum p r (fun i u => C i (t a) u)).symm
  have h3 : ∑ i, r i * av p (fun u => C i u u) = av p (fun u => ∑ i, r i * C i u u) :=
    (av_wsum p r (fun i u => C i u u)).symm
  have h4 : ∑ i, r i * av p (fun u => av p (C i u)) =
      av p (fun u => av p (fun v => ∑ i, r i * C i u v)) := by
    have hin : ∀ u, av p (fun v => ∑ i, r i * C i u v) = ∑ i, r i * av p (C i u) :=
      fun u => av_wsum p r (fun i v => C i u v)
    simp only [hin]
    exact (av_wsum p r (fun i u => av p (C i u))).symm
  have hsplit : ∀ i, r i * ((∑ a, ∑ b, C i (t a) (t b)) - 2 * n * (∑ a, av p (C i (t a))) -
      n * av p (fun u => C i u u) + n * ((n : ℝ) + 1) * av p (fun u => av p (C i u))) =
      r i * (∑ a, ∑ b, C i (t a) (t b)) - 2 * n * (r i * ∑ a, av p (C i (t a))) -
      n * (r i * av p (fun u => C i u u)) +
      n * ((n : ℝ) + 1) * (r i * av p (fun u => av p (C i u))) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    h1, h2, h3, h4]

end Parisi.PinRemoval.Proofs
