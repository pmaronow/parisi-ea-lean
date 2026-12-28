module
public import Parisi.PinCoefficients.Statements.Selector

namespace Parisi.PinCoefficients.Proofs

open Parisi

private lemma diff_sum_mono {ι : Type} [Fintype ι] (α : ι → ℕ) (s : Finset (ι → ℕ))
    (c : (ι → ℕ) → ℝ) :
    Parisi.PC.diff α (fun y => ∑ β ∈ s, c β * Parisi.PC.mono β y) =
      ∑ β ∈ s, c β * Parisi.PC.diff α (Parisi.PC.mono β) := by
  unfold Parisi.PC.diff
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

private lemma poly_sub_eq {ι : Type} [Fintype ι] (p : Parameters) (d : Dim) (q : ℕ)
    (u v : (ι → ℕ) → ℝ) (y : ι → ℝ) :
    Parisi.PC.poly p d q u y - Parisi.PC.poly p d q v y =
      ∑ β ∈ Parisi.PC.box ι q,
        (Parisi.PC.tau d ^ (∑ x, β x) * Parisi.PC.mgf p β * (u β - v β)) * Parisi.PC.mono β y := by
  unfold Parisi.PC.poly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

public theorem PCIsolate : Parisi.PCIsolateStatement := by
  intro hS hB ι inst p d α u v
  dsimp only
  have hsel := (hS ι α).2
  have hα : α ∈ Parisi.PC.box ι (∑ x, α x) := (hB ι α (∑ x, α x) le_rfl).1
  have hfun : (fun y => Parisi.PC.poly p d (∑ x, α x) u y - Parisi.PC.poly p d (∑ x, α x) v y)
      = fun y => ∑ β ∈ Parisi.PC.box ι (∑ x, α x),
          (Parisi.PC.tau d ^ (∑ x, β x) * Parisi.PC.mgf p β * (u β - v β)) * Parisi.PC.mono β y :=
    funext fun y => poly_sub_eq p d _ u v y
  rw [hfun, diff_sum_mono, Finset.sum_eq_single_of_mem α hα]
  · simp [hsel α hα]
  · intro β hβ hne
    simp [hsel β hβ, hne]

end Parisi.PinCoefficients.Proofs
