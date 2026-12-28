module
public import Parisi.NearFull.Statements.Factor

namespace Parisi.NearFull.Proofs

private theorem edgeEntry_zero_profile {W : Type} (e : Edge W) :
    edgeEntry (0 : Profile W) e = 0 := by
  obtain ⟨s, hs⟩ := e
  unfold edgeEntry
  induction s using Sym2.ind with
  | h i j =>
    dsimp only
    rw [Sym2.lift_mk]
    simp

public theorem nfZeroEnergy : Parisi.nfZeroEnergyStatement := by
  intro p W _ _ z
  funext τ
  simp only [profileEnergy, amplitudeEnergy, amplitudes, feature, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, edgeEntry_zero_profile, mul_zero, Real.sqrt_zero,
    zero_mul, Finset.sum_const_zero, add_zero]
  rfl

end Parisi.NearFull.Proofs
