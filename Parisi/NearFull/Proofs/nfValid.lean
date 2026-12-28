module
public import Parisi.NearFull.Statements.Rows

namespace Parisi.NearFull.Proofs

private theorem retained_valid {V : Type} [DecidableEq V]
    (K : Profile V) (α : ℝ) (s : Finset V) (hK : ValidProfile K) (hα : 0 < α) :
    ValidProfile (Parisi.Local.retained K α s) := by
  unfold ValidProfile at hK ⊢
  obtain ⟨hs, hn, hd⟩ := hK
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    show K x.val y.val / α = K y.val x.val / α
    rw [hs x.val y.val]
  · intro x y
    show 0 ≤ K x.val y.val / α
    exact div_nonneg (hn _ _) hα.le
  · intro x
    show K x.val x.val / α = 0
    rw [hd x.val, zero_div]

private theorem restored_valid {V : Type} [DecidableEq V]
    (K : Profile V) (α : ℝ) (s : Finset V) (hK : ValidProfile K) (hα : 0 < α) :
    ValidProfile (Parisi.Local.restored K α s) := by
  unfold ValidProfile at hK ⊢
  obtain ⟨hs, hn, hd⟩ := hK
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    show (if x ∈ s ∧ y ∈ s then K x y / α else 0) =
      (if y ∈ s ∧ x ∈ s then K y x / α else 0)
    by_cases h : x ∈ s ∧ y ∈ s
    · simp [h, hs x y]
    · have h' : ¬ (y ∈ s ∧ x ∈ s) := fun h'' => h ⟨h''.2, h''.1⟩
      simp [h, h']
  · intro x y
    show 0 ≤ (if x ∈ s ∧ y ∈ s then K x y / α else 0)
    by_cases h : x ∈ s ∧ y ∈ s
    · simp only [h, and_self, ↓reduceIte]
      exact div_nonneg (hn x y) hα.le
    · simp [h]
  · intro x
    show (if x ∈ s ∧ x ∈ s then K x x / α else 0) = 0
    by_cases h : x ∈ s ∧ x ∈ s
    · simp [h, hd x]
    · have h' : ¬ x ∈ s := fun hx => h ⟨hx, hx⟩
      simp [h']

public theorem nfValid : Parisi.nfValidStatement := by
  unfold Parisi.nfValidStatement
  intro V _ K α s hK hα
  exact ⟨retained_valid K α s hK hα, restored_valid K α s hK hα⟩

end Parisi.NearFull.Proofs
