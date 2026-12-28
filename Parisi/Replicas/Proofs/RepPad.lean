module
public import Parisi.Replicas.Statements.Continuity

namespace Parisi.Replicas.Proofs

private theorem repPad_continuous_aux {V : Type} (n : ℕ) :
    Continuous (Parisi.repPad (V := V) n) := by
  apply continuous_pi
  intro i
  by_cases hi : i < n
  · have h : (fun x : Fin n → Parisi.Spin V => Parisi.repPad n x i) =
        fun x => x ⟨i, hi⟩ := by
      funext x
      simp [Parisi.repPad, hi]
    rw [h]
    exact continuous_apply _
  · have h : (fun x : Fin n → Parisi.Spin V => Parisi.repPad n x i) =
        fun _ => fun _ => false := by
      funext x
      simp [Parisi.repPad, hi]
    rw [h]
    exact continuous_const

private theorem repTruncate_continuous_aux {V : Type} (n : ℕ) :
    Continuous (Parisi.repTruncate (V := V) n) := by
  unfold Parisi.repTruncate
  exact (repPad_continuous_aux n).comp
    (continuous_pi fun i : Fin n => continuous_apply (i : ℕ))

private theorem repTruncate_agree_aux {V : Type} (n : ℕ) (σ : ℕ → Parisi.Spin V) (i : ℕ)
    (hi : i < n) : σ i = Parisi.repTruncate n σ i := by
  simp [Parisi.repTruncate, Parisi.repPad, hi]

public theorem RepPad : Parisi.RepPadStatement := by
  intro V n
  exact ⟨repPad_continuous_aux n, repTruncate_continuous_aux n,
    fun σ i hi => repTruncate_agree_aux n σ i hi⟩

end Parisi.Replicas.Proofs
