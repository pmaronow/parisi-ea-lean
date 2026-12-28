module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open Parisi

private theorem sign_pair_add (A c : ℝ) :
    Real.exp (A + Parisi.sign true * c) + Real.exp (A + Parisi.sign false * c) =
      Real.exp A * (2 * Real.cosh c) := by
  have ht : Parisi.sign true = 1 := by simp [Parisi.sign]
  have hf : Parisi.sign false = -1 := by simp [Parisi.sign]
  rw [ht, hf, Real.cosh_eq]
  simp only [one_mul, neg_one_mul, Real.exp_add]
  ring

private theorem spin_sum_split {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (H : (V → Bool) → ℝ) :
    ∑ σ : V → Bool, Real.exp (H σ) = ∑ b : Bool, ∑ τ : ({j : V // j ≠ i} → Bool),
      Real.exp (H ((Equiv.piSplitAt i (fun _ : V => Bool)).symm (b, τ))) := by
  calc ∑ σ : V → Bool, Real.exp (H σ)
      = ∑ q : Bool × ({j : V // j ≠ i} → Bool),
          Real.exp (H ((Equiv.piSplitAt i (fun _ : V => Bool)).symm q)) :=
        (Equiv.sum_comp (Equiv.piSplitAt i (fun _ : V => Bool)).symm
          (fun σ => Real.exp (H σ))).symm
    _ = _ := Fintype.sum_prod_type _

public theorem SensSplitPartition : Parisi.SensSplitPartitionStatement := by
  intro hE p V _ _ K hK i h z
  unfold Parisi.partition
  rw [spin_sum_split i (Parisi.profileEnergy p K (Parisi.sensPin p i h z))]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have key : ∀ b : Bool,
      Parisi.profileEnergy p K (Parisi.sensPin p i h z)
          ((Equiv.piSplitAt i (fun _ : V => Bool)).symm (b, τ)) =
        Parisi.profileEnergy p (Parisi.cavityProfile K i) (Parisi.sensProject i z).1 τ +
          Parisi.sign b * (h + Local.incident p K i (Parisi.sensProject i z).2 τ) := by
    intro b
    have hb := hE p V K hK i h z ((Equiv.piSplitAt i (fun _ : V => Bool)).symm (b, τ))
    have hx : ∀ (b : Bool) (τ : {j : V // j ≠ i} → Bool),
        ((Equiv.piSplitAt i (fun _ : V => Bool)).symm (b, τ)) i = b :=
      fun b τ => congrArg Prod.fst ((Equiv.piSplitAt i (fun _ : V => Bool)).apply_symm_apply (b, τ))
    have hr : ∀ (b : Bool) (τ : {j : V // j ≠ i} → Bool),
        (fun j : {j : V // j ≠ i} => ((Equiv.piSplitAt i (fun _ : V => Bool)).symm (b, τ)) j.val)
          = τ :=
      fun b τ => congrArg Prod.snd ((Equiv.piSplitAt i (fun _ : V => Bool)).apply_symm_apply (b, τ))
    dsimp only at hb
    rw [hb, hr b τ, hx b τ]
  rw [key true, key false]
  exact sign_pair_add _ _

end Parisi.Sensitivity.Proofs

public theorem Parisi.SensSplitPartition : Parisi.SensSplitPartitionStatement :=
  Parisi.Sensitivity.Proofs.SensSplitPartition
