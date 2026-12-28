module
public import Parisi.RetentionIdentity.Statements.Finite

@[expose] public section
namespace Parisi
open Local Contracts

theorem riValid_of_profile : riValidStatement := by
  intro V K hK a ha s
  exact ⟨fun i j => congrArg (· / a) (hK.1 i.val j.val),
    fun i j => div_nonneg (hK.2.1 i.val j.val) ha.le,
    fun i => by simp [retained, hK.2.2]⟩

theorem riTotal_of_empty (hempty : riEmptyStatement) : riTotalStatement := by
  intro V _ _ p K
  cases isEmpty_or_nonempty V with
  | inl h => simp [hempty V p K]
  | inr h =>
    change (Fintype.card V : ℝ) * (riD p K / Fintype.card V) = riD p K
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem riSiteTrace_of_profile (prof : ProfileStatement) (total : riTotalStatement) :
    riSiteStatement ∧ riTraceStatement := by
  have rad : ∀ (V : Type) [Fintype V] (K : Profile V), ∃ C : Radius, ∀ i, row K i ≤ C.val := by
    intro V _ K
    obtain ⟨r, hr⟩ := (Set.finite_range (row K)).bddAbove
    exact ⟨⟨max 1 r, le_max_left _ _⟩, fun i => (hr ⟨i, rfl⟩).trans (le_max_right _ _)⟩
  constructor
  · intro p V _ _ _ K hK i
    obtain ⟨C, hC⟩ := rad V K
    have h := ((prof p V K C hK hC).1 i).2.2.2.2.2.2
    rw [total V p K, total (Outside i) p (cavityProfile K i)] at h
    exact h
  · intro p V _ _ _ K hK
    obtain ⟨C, hC⟩ := rad V K
    exact (prof p V K C hK hC).2.1

theorem riFinite_of_leaves (empty : riEmptyStepStatement) (field : riFieldMeanStepStatement)
    (spin : SpinKernelStatement) (prof : ProfileStatement) : riFiniteStatement := by
  have e := empty spin
  have t := riTotal_of_empty e
  obtain ⟨s, tr⟩ := riSiteTrace_of_profile prof t
  exact ⟨fun V _ _ p K => (spin.2.2.1 V p K).2.1, e, t, riValid_of_profile, s, tr, field s⟩

end Parisi
