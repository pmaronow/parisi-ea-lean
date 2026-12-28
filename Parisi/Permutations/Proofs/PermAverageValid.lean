module
public import Parisi.Permutations.Statements.Average

namespace Parisi.Permutations.Proofs

private theorem permAverage_apply {V : Type} [Fintype V] [DecidableEq V]
    (K : Parisi.Profile V) (i j : V) :
    Parisi.permAverage K i j =
      (∑ π : Equiv.Perm V, K (π i) (π j)) / (Fintype.card (Equiv.Perm V) : ℝ) :=
  rfl

private theorem permAverage_symm {V : Type} [Fintype V] [DecidableEq V]
    (K : Parisi.Profile V) (hsym : ∀ x y, K x y = K y x) (i j : V) :
    Parisi.permAverage K i j = Parisi.permAverage K j i := by
  rw [permAverage_apply, permAverage_apply]
  congr 1
  exact Finset.sum_congr rfl fun π _ => hsym (π i) (π j)

private theorem permAverage_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (K : Parisi.Profile V) (hnn : ∀ x y, 0 ≤ K x y) (i j : V) :
    0 ≤ Parisi.permAverage K i j := by
  rw [permAverage_apply]
  exact div_nonneg (Finset.sum_nonneg fun π _ => hnn (π i) (π j)) (Nat.cast_nonneg _)

private theorem permAverage_diag {V : Type} [Fintype V] [DecidableEq V]
    (K : Parisi.Profile V) (hdiag : ∀ x, K x x = 0) (i : V) :
    Parisi.permAverage K i i = 0 := by
  rw [permAverage_apply]
  have h : ∑ π : Equiv.Perm V, K (π i) (π i) = 0 :=
    Finset.sum_eq_zero fun π _ => hdiag (π i)
  rw [h, zero_div]

public theorem PermAverageValid : Parisi.PermAverageValidStatement := by
  intro V _ _ K hK
  unfold Parisi.ValidProfile at hK ⊢
  obtain ⟨hsym, hnn, hdiag⟩ := hK
  exact ⟨fun i j => permAverage_symm K hsym i j,
    fun i j => permAverage_nonneg K hnn i j,
    fun i => permAverage_diag K hdiag i⟩

end Parisi.Permutations.Proofs
