module
public import Parisi.NearFull.Statements.Cost

namespace Parisi.NearFull.Proofs

open Parisi.Local

private lemma rowSum_le_card {V : Type} [Fintype V] (K : Profile V) (c : ℝ)
    (h : ∀ i, row K i ≤ c) : ∑ i, row K i ≤ (Fintype.card V : ℝ) * c := by
  calc ∑ i, row K i ≤ ∑ _i : V, c := Finset.sum_le_sum fun i _ => h i
    _ = (Fintype.card V : ℝ) * c := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma nfGone_nonneg {V : Type} [DecidableEq V] (s : Finset V) (i : V) :
    0 ≤ Parisi.nfGone s i := by
  unfold Parisi.nfGone
  split_ifs <;> norm_num

private lemma nfGone_sum {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) :
    ∑ i, Parisi.nfGone s i = (Fintype.card V : ℝ) - (s.card : ℝ) := by
  have hpt : ∀ i, Parisi.nfGone s i = if i ∈ sᶜ then 1 else 0 := by
    intro i
    unfold Parisi.nfGone
    by_cases h : i ∈ s <;> simp [h]
  have hfilt : (Finset.univ.filter (fun i => i ∈ sᶜ)) = sᶜ := by
    ext x
    simp
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_boole, hfilt,
    Finset.card_compl, Nat.cast_sub (Finset.card_le_univ s)]

public theorem nfChargeBounds : Parisi.nfChargeBoundsStatement := by
  unfold Parisi.nfChargeBoundsStatement
  intro V _ _ K C s h
  refine ⟨rowSum_le_card K C.val h, ?_⟩
  calc ∑ i, Parisi.nfGone s i * row K i
      ≤ ∑ i, Parisi.nfGone s i * C.val :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (nfGone_nonneg s i)
    _ = (∑ i, Parisi.nfGone s i) * C.val := (Finset.sum_mul _ _ _).symm
    _ = ((Fintype.card V : ℝ) - (s.card : ℝ)) * C.val := by rw [nfGone_sum]

end Parisi.NearFull.Proofs
