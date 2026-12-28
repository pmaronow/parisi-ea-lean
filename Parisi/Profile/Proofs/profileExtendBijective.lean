module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open Parisi.Local (Outside)

private theorem profileExtend_self {V : Type} [DecidableEq V] (i : V)
    (s : (Outside i → Bool) × Bool) : Parisi.profileExtend i s i = s.2 := by
  simp [Parisi.profileExtend]

private theorem profileExtend_ne {V : Type} [DecidableEq V] (i : V)
    (s : (Outside i → Bool) × Bool) (j : V) (hj : j ≠ i) :
    Parisi.profileExtend i s j = s.1 ⟨j, hj⟩ := by
  simp [Parisi.profileExtend, hj]

private theorem profileExtend_injective_aux {V : Type} [DecidableEq V] (i : V) :
    Function.Injective (Parisi.profileExtend i) := by
  rintro ⟨τ, b⟩ ⟨τ', b'⟩ h
  have h1 := congrFun h i
  rw [profileExtend_self, profileExtend_self] at h1
  have hb : b = b' := h1
  subst hb
  refine Prod.ext ?_ rfl
  funext ⟨j, hj⟩
  have h2 := congrFun h j
  rw [profileExtend_ne i _ j hj, profileExtend_ne i _ j hj] at h2
  exact h2

private theorem profileExtend_surjective_aux {V : Type} [DecidableEq V] (i : V) :
    Function.Surjective (Parisi.profileExtend i) := by
  intro σ
  refine ⟨(fun j : Outside i => σ j.val, σ i), ?_⟩
  funext j
  by_cases hj : j = i
  · rw [hj]
    exact profileExtend_self i _
  · exact profileExtend_ne i _ j hj

public theorem profileExtendBijective : Parisi.profileExtendBijectiveStatement := by
  intro V _ i
  exact ⟨profileExtend_injective_aux i, profileExtend_surjective_aux i⟩

end Parisi.Profile.Proofs
