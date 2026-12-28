module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial Parisi.Contracts

private theorem crRep_mono_aux {d : Dim} {L : Side} {n v R : ℕ} {a a' : ℝ}
    {F : Test d L} (h : crRep n v R a F) (ha : a ≤ a') : crRep n v R a' F := by
  obtain ⟨G, hV, hw, hm, hv⟩ := h
  exact ⟨G, hV, hw, hm.trans ha, hv⟩

private theorem crRep_zero_aux {d : Dim} {L : Side} (n v R : ℕ) :
    crRep n v R 0 (fun _ => 0 : Test d L) := by
  refine ⟨⟨v, []⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp at hx
  · simp
  · simp [Form.mass]
  · intro σ
    simp [Form.value]

private theorem crRep_sum_aux {d : Dim} {L : Side} {n v R : ℕ} {a : ℝ}
    (hlin : CRRepLinearStatement) {ι : Type} [DecidableEq ι]
    (f : ι → Test d L) (t : ι → ℝ) (I : Finset ι) :
    (∀ z ∈ I, crRep n v R a (f z)) →
      crRep n v R ((∑ z ∈ I, |t z|) * a) (fun σ => ∑ z ∈ I, t z * f z σ) := by
  refine Finset.induction_on I ?_ ?_
  · intro _
    have e : (∑ z ∈ (∅ : Finset ι), |t z|) * a = 0 := by simp
    have e2 : (fun σ => ∑ z ∈ (∅ : Finset ι), t z * f z σ) = fun _ => 0 := by
      funext σ
      simp
    rw [e, e2]
    exact crRep_zero_aux n v R
  · intro j I hj ih hf
    have hfj : crRep n v R a (f j) := hf j (Finset.mem_insert_self j I)
    have hfI : ∀ z ∈ I, crRep n v R a (f z) :=
      fun z hz => hf z (Finset.mem_insert_of_mem hz)
    have h := ih hfI
    have key := hlin d L n v R (fun σ => ∑ z ∈ I, t z * f z σ) (f j)
      ((∑ z ∈ I, |t z|) * a) a (t j) h hfj
    have e1 : (∑ z ∈ insert j I, |t z|) * a = (∑ z ∈ I, |t z|) * a + |t j| * a := by
      rw [Finset.sum_insert hj]
      ring
    have e2 : (fun σ => ∑ z ∈ insert j I, t z * f z σ) =
        (fun σ => (∑ z ∈ I, t z * f z σ) + t j * f j σ) := by
      funext σ
      rw [Finset.sum_insert hj]
      ring
    rw [e1, e2]
    exact key

public theorem CRRepSum : Parisi.CRRepSumStatement := by
  classical
  intro hlin d L n v R a Y ha ι I f t hf hY
  have hmain := crRep_sum_aux (d := d) (L := L) (n := n) (v := v) (R := R) (a := a)
    hlin f t I hf
  have hbound : (∑ z ∈ I, |t z|) * a ≤ Y * a := mul_le_mul_of_nonneg_right hY ha
  exact crRep_mono_aux hmain hbound

end Parisi.ComparisonRecursion.Proofs
