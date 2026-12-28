module
public import Parisi.Typical.Statements.Tests

@[expose] public section
noncomputable section

namespace Parisi.Typical.Proofs

private def trOne : Parisi.Signed := ⟨1, by norm_num, by norm_num⟩

private def trPair (n : ℕ) (U : Parisi.Typical.Upper n) (i j : Fin n) : Parisi.Signed :=
  if h : i < j then U ⟨(i, j), h⟩
  else if h' : j < i then U ⟨(j, i), h'⟩
  else trOne

private theorem trPair_of_lt {n : ℕ} (U : Parisi.Typical.Upper n) {i j : Fin n} (h : i < j) :
    trPair n U i j = U ⟨(i, j), h⟩ := by
  simp [trPair, h]

private theorem trPair_of_gt {n : ℕ} (U : Parisi.Typical.Upper n) {i j : Fin n} (h : j < i) :
    trPair n U i j = U ⟨(j, i), h⟩ := by
  simp [trPair, h, not_lt.mpr h.le]

private theorem trPair_of_eq {n : ℕ} (U : Parisi.Typical.Upper n) (i : Fin n) :
    trPair n U i i = trOne := by
  simp [trPair]

private theorem continuous_trPair (n : ℕ) (i j : Fin n) :
    Continuous (fun U : Parisi.Typical.Upper n => trPair n U i j) := by
  rcases lt_trichotomy i j with h | h | h
  · have e : (fun U : Parisi.Typical.Upper n => trPair n U i j) = fun U => U ⟨(i, j), h⟩ := by
      funext U
      exact trPair_of_lt U h
    rw [e]
    exact continuous_apply _
  · subst h
    have e : (fun U : Parisi.Typical.Upper n => trPair n U i i) = fun _ => trOne := by
      funext U
      exact trPair_of_eq U i
    rw [e]
    exact continuous_const
  · have e : (fun U : Parisi.Typical.Upper n => trPair n U i j) = fun U => U ⟨(j, i), h⟩ := by
      funext U
      exact trPair_of_gt U h
    rw [e]
    exact continuous_apply _

private def trFill (n : ℕ) : ContinuousMap (Parisi.Typical.Upper n) (Parisi.Block 1 n) :=
  ⟨fun U i j => trPair n U i j,
    continuous_pi fun i => continuous_pi fun j => continuous_trPair n i j⟩

public theorem TypicalRestore : Parisi.TypicalRestoreStatement := by
  unfold Parisi.TypicalRestoreStatement
  intro n
  refine ⟨trFill n, fun R hR hdiag => ?_⟩
  have hsym : ∀ a b : ℕ, R a b = R b a := hR.1
  show (fun i j => trPair n (Parisi.Typical.upper n R) i j) = Parisi.block n R
  funext i j
  rcases lt_trichotomy i j with h | h | h
  · exact (trPair_of_lt _ h).trans rfl
  · subst h
    exact (trPair_of_eq _ i).trans (Subtype.ext (hdiag i.val).symm)
  · exact (trPair_of_gt _ h).trans (hsym j.val i.val)

end Parisi.Typical.Proofs
