module
public import Parisi.NearFull.Statements.Transfer

namespace Parisi.NearFull.Proofs

private theorem edge_elim_of_isEmpty {V : Type} [IsEmpty V] (e : Parisi.Edge V) : False := by
  obtain ⟨s, _⟩ := e
  exact Sym2.inductionOn s (fun a _ => isEmptyElim a)

private theorem feature_elim_of_isEmpty {V : Type} [IsEmpty V] (x : Parisi.Features V) : False :=
  Sum.elim (fun v => isEmptyElim v) (fun e => edge_elim_of_isEmpty e) x

private theorem profileEnergy_eq_zero_of_isEmpty {V : Type} [Fintype V] [DecidableEq V]
    [IsEmpty V] (p : Parisi.Parameters) (K : Parisi.Profile V) (z : Parisi.Noise V)
    (σ : Parisi.Spin V) : Parisi.profileEnergy p K z σ = 0 := by
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy
  exact Finset.sum_eq_zero fun e _ => (feature_elim_of_isEmpty e).elim

private theorem partition_eq_one_of_isEmpty {V : Type} [Fintype V] [DecidableEq V] [IsEmpty V]
    (hK : Parisi.Contracts.SpinKernelStatement) (p : Parisi.Parameters) (K : Parisi.Profile V)
    (z : Parisi.Noise V) : Parisi.partition (Parisi.profileEnergy p K z) = 1 := by
  unfold Parisi.Contracts.SpinKernelStatement at hK
  exact (hK.1 V (Parisi.profileEnergy p K z)).2.2.2.1 inferInstance
    (fun σ => profileEnergy_eq_zero_of_isEmpty p K z σ)

public theorem nfTotal : Parisi.nfTotalStatement := by
  unfold Parisi.nfTotalStatement
  intro hK p V _ _ K
  rcases isEmpty_or_nonempty V with hV | hV
  · have hz : ∀ z : Parisi.Noise V, Parisi.nfLogZ p K z = 0 := fun z => by
      unfold Parisi.nfLogZ
      rw [partition_eq_one_of_isEmpty hK p K z, Real.log_one]
    simp only [hz, MeasureTheory.integral_zero]
    unfold Parisi.nfTotal
    simp
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    unfold Parisi.nfTotal Parisi.pressure Parisi.nfLogZ
    field_simp

end Parisi.NearFull.Proofs
