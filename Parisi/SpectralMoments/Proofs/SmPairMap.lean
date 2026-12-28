module
public import Parisi.SpectralMoments.Statements.Replicas

namespace Parisi.SpectralMoments.Proofs

open MeasureTheory

private lemma slot_injective {a b : ℕ} (hab : a ≠ b) :
    Function.Injective (fun j : Fin 2 => if j = 0 then a else b) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hab]

private lemma measurable_smPick_slots {d : Parisi.Dim} {L : Parisi.Side} (a b : ℕ) :
    Measurable (Parisi.smPick (d := d) (L := L) a b) := by
  unfold Parisi.smPick Parisi.sampleAt
  exact measurable_pi_iff.mpr fun j => measurable_pi_apply _

private lemma smPick_map_eq_pi (hr : Parisi.Contracts.ReplicasStatement) (d : Parisi.Dim) (L : Parisi.Side)
    (G : Parisi.Law (Parisi.Spin (Parisi.Torus d L))) (a b : ℕ) (hab : a ≠ b) :
    (Parisi.replicas G).toMeasure.map (Parisi.smPick (d := d) (L := L) a b) =
      Measure.pi (fun _ : Fin 2 => G.toMeasure) :=
  (hr.1 (Parisi.Spin (Parisi.Torus d L))).2 G 2 _ (slot_injective hab)

public theorem SmPairMap : Parisi.SmPairMapStatement := by
  unfold Parisi.SmPairMapStatement
  intro hr d L G a b hab
  refine ⟨measurable_smPick_slots a b, ?_⟩
  rw [smPick_map_eq_pi hr d L G a b hab, smPick_map_eq_pi hr d L G 0 1 (by norm_num)]

end Parisi.SpectralMoments.Proofs
