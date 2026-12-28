module
public import Parisi.PinSeries.Statements.Basics

public section
namespace Parisi
open Contracts Spatial

theorem psOrigin : PsOriginStatement := by
  intro d L
  constructor
  · let : Fact (1 < L.val) := ⟨Nat.lt_of_lt_of_le (by decide : 1 < 3) L.property⟩
    intro h
    have he := congrFun h (⟨0, d.property⟩ : Axis d)
    simp [unit, axis] at he
  · intro p i B x s U
    have he : swappedProfile x s 0 = torusK d L := by
      funext z w
      simp [swappedProfile]
    unfold along expect
    rw [he]

theorem psSupport : PsSupportStatement := by
  intro d L n U hu
  refine ⟨fun σ τ h => congrArg abs (hu σ τ h), ?_⟩
  intro B k σ τ h
  have hn : ∀ j < n, σ j = τ j :=
    fun j hj => h j (Nat.lt_of_lt_of_le hj (Nat.le_add_right n k))
  have hk : ∀ j < k, σ (n+j) = τ (n+j) :=
    fun j hj => h _ (Nat.add_lt_add_left hj n)
  have h₁ : (∀ j < n, σ j ∈ pinEvent B) ↔ (∀ j < n, τ j ∈ pinEvent B) :=
    forall_congr' fun j => forall_congr' fun hj => by rw [hn j hj]
  have h₂ : (∀ j < k, σ (n+j) ∉ pinEvent B) ↔ (∀ j < k, τ (n+j) ∉ pinEvent B) :=
    forall_congr' fun j => forall_congr' fun hj => by rw [hk j hj]
  change hits n k B σ * U σ = hits n k B τ * U τ
  rw [hu σ τ hn]
  unfold hits
  split
  · rename_i h
    rw [ite_eq_left ((and_congr h₁ h₂).mp h)]
  · rename_i h
    rw [ite_eq_right (mt (and_congr h₁ h₂).mpr h)]

theorem psBasics_of_laws (tuple : PsTupleLawStatement) (test : PsTestLawStatement)
    (env : PsAmbientLawStatement) (rep : ReplicasStatement) (aux : AuxKernelStatement) :
    PsBasicsStatement :=
  ⟨psOrigin, tuple rep, test (tuple rep), psSupport, env aux (test (tuple rep))⟩

end Parisi
