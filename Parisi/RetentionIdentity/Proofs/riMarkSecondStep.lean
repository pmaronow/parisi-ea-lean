module
public import Parisi.RetentionIdentity.Statements.Sampling

namespace Parisi.RetentionIdentity.Proofs

private theorem riBit_mul_self_aux {V : Type} [DecidableEq V] (s : Finset V) (j : V) :
    riBit s j * riBit s j = riBit s j := by
  unfold riBit
  split_ifs <;> norm_num

private theorem riBit_erase_aux {V : Type} [DecidableEq V] (s : Finset V) {i j : V}
    (h : j ≠ i) : riBit (s.erase i) j = riBit s j := by
  unfold riBit
  by_cases hj : j ∈ s
  · have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨h, hj⟩
    simp only [hj, hj', ↓reduceIte]
  · have hj' : j ∉ s.erase i := fun h' => hj (Finset.mem_of_mem_erase h')
    simp only [hj, hj', ↓reduceIte]

public theorem riMarkSecondStep : Parisi.riMarkSecondStepStatement := by
  unfold riMarkSecondStepStatement riMarkSecondStatement
  intro hInd hFirst V _ _ a ha i j k hji hki
  unfold riIndependentStatement at hInd
  unfold riMarkFirstStatement at hFirst
  have h1 := hFirst V a ha i j hji
  split_ifs with hjk
  · calc ∑ s, riMark a i s * riBit s j * riBit s k
        = ∑ s, riMark a i s * riBit s j := by
          rw [← hjk]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [mul_assoc, riBit_mul_self_aux]
      _ = a := h1
  · have hf : ∀ s : Finset V, k ∈ s →
        riBit (s.erase k) i * riBit (s.erase k) j = riBit s i * riBit s j := by
      intro s _
      rw [riBit_erase_aux s (Ne.symm hki), riBit_erase_aux s hjk]
    have hI := hInd V a k (fun s => riBit s i * riBit s j) hf
    have hc : ∀ s : Finset V,
        riMark a i s * riBit s j = Local.bernoulliMass a s * (riBit s i * riBit s j) / a := by
      intro s
      unfold riMark
      ring
    have h2 : (∑ s, Local.bernoulliMass a s * (riBit s i * riBit s j)) / a = a := by
      calc (∑ s, Local.bernoulliMass a s * (riBit s i * riBit s j)) / a
          = ∑ s, riMark a i s * riBit s j := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun s _ => (hc s).symm
        _ = a := h1
    have hS : ∑ s, Local.bernoulliMass a s * (riBit s i * riBit s j) = a * a :=
      (div_eq_iff ha.ne').mp h2
    have hkey : ∀ s : Finset V,
        riMark a i s * riBit s j * riBit s k
          = Local.bernoulliMass a s * riBit s k * (riBit s i * riBit s j) / a := by
      intro s
      unfold riMark
      ring
    rw [hS] at hI
    calc ∑ s, riMark a i s * riBit s j * riBit s k
        = (∑ s, Local.bernoulliMass a s * riBit s k * (riBit s i * riBit s j)) / a := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun s _ => hkey s
      _ = a ^ 2 := by
          rw [hI, div_eq_iff ha.ne']
          ring

end Parisi.RetentionIdentity.Proofs
