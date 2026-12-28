module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open Parisi Parisi.Spatial

private lemma energy_diff_eq (p : Parameters) (d : Dim) (L : Side)
    (B A : Finset (Torus d L)) (env : Env d L) (σ : Spin (Torus d L))
    (hcol : ∀ c : Features (Torus d L),
      amplitudes p (torusK d L) c * PP.zeroPins B env.1 c *
        (feature (PP.force B A σ) c - feature σ c) =
      PP.delta B A σ c * (Real.sqrt (PP.v p d) * env.1 c)) :
    amplitudeEnergy (amplitudes p (torusK d L)) (PP.zeroPins B env.1)
        (PP.force B A σ) =
      amplitudeEnergy (amplitudes p (torusK d L)) (PP.zeroPins B env.1) σ +
        ∑ c, PP.delta B A σ c * (Real.sqrt (PP.v p d) * env.1 c) := by
  have hs : ∑ c, PP.delta B A σ c * (Real.sqrt (PP.v p d) * env.1 c) =
      ∑ c, (amplitudes p (torusK d L) c * PP.zeroPins B env.1 c *
          feature (PP.force B A σ) c -
        amplitudes p (torusK d L) c * PP.zeroPins B env.1 c * feature σ c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hcol c]
    ring
  unfold amplitudeEnergy
  rw [hs, Finset.sum_sub_distrib]
  ring

public theorem PPNTilt : Parisi.PPNTiltStatement := by
  intro p i d L B A env σ hext hcol
  have hdiff := energy_diff_eq p d L B A env σ hcol
  have h1 : Parisi.PP.zeroH p i B env (PP.force B A σ) =
      amplitudeEnergy (amplitudes p (torusK d L)) (PP.zeroPins B env.1)
          (PP.force B A σ) +
        Real.log (extra (amp d L i B) env.2 (PP.force B A σ)) := rfl
  have h0 : Parisi.PP.zeroH p i B env σ =
      amplitudeEnergy (amplitudes p (torusK d L)) (PP.zeroPins B env.1) σ +
        Real.log (extra (amp d L i B) env.2 σ) := rfl
  rw [h1, h0, hext, hdiff]
  simp only [Real.exp_add, Real.exp_sum]
  unfold PP.tilt
  ring

end Parisi.PinProducts.Proofs
