module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

private theorem edgeEntry_affine {V : Type} (A B : Parisi.Profile V) (t : ℝ)
    (e : Parisi.Edge V) :
    Parisi.edgeEntry (fun z w => (1 - t) * A z w + t * B z w) e
      = (1 - t) * Parisi.edgeEntry A e + t * Parisi.edgeEntry B e := by
  obtain ⟨e, _⟩ := e
  induction e using Sym2.inductionOn with
  | hf a b =>
    simp only [Parisi.edgeEntry, Sym2.lift_mk]
    ring

private theorem heat_coeff (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side)
    (x s : Parisi.Torus d L) (θ : ℝ) (j : Parisi.Features (Parisi.Torus d L)) :
    Real.sqrt ((1 - θ) * Parisi.xsVar p (Parisi.torusK d L) j
        + θ * Parisi.xsVar p (Parisi.Spatial.swappedProfile x s 1) j)
      = Parisi.amplitudes p (Parisi.Spatial.swappedProfile x s θ) j := by
  have hθ : Parisi.Spatial.swappedProfile x s θ
      = fun z w => (1 - θ) * Parisi.torusK d L z w
          + θ * Parisi.torusK d L (Equiv.swap x (x + s) z) (Equiv.swap x (x + s) w) := rfl
  have hB : Parisi.Spatial.swappedProfile x s 1
      = fun z w => Parisi.torusK d L (Equiv.swap x (x + s) z) (Equiv.swap x (x + s) w) := by
    funext z w
    simp [Parisi.Spatial.swappedProfile]
  rcases j with i | e
  · simp only [Parisi.xsVar, Parisi.amplitudes, Sum.elim_inl]
    congr 1
    ring
  · simp only [Parisi.xsVar, Parisi.amplitudes, Sum.elim_inr]
    rw [hB, hθ, edgeEntry_affine (Parisi.torusK d L)
      (fun z w => Parisi.torusK d L (Equiv.swap x (x + s) z) (Equiv.swap x (x + s) w)) θ e]
    congr 1
    ring

public theorem XsProfileLine : Parisi.XsProfileLineStatement := by
  intro d L p x s θ z h
  funext c
  simp only [Parisi.xsEnergy, Parisi.xsV, Parisi.xsW, Parisi.profileEnergy,
    Parisi.amplitudeEnergy, Parisi.Local.heatPoint]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [heat_coeff p d L x s θ j]

end Parisi.ExchangeScore.Proofs
