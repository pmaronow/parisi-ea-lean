module
public import Parisi.GibbsSpecification.Statements.Continuity

namespace Parisi.GibbsSpecification.Proofs

private theorem sign_continuous : Continuous Parisi.sign :=
  continuous_of_discreteTopology

private theorem disorder_at_continuous {d : Parisi.Dim} (x : Parisi.Lattice d)
    (o : Option (Parisi.Axis d)) :
    Continuous (fun q : Parisi.Disorder d (Parisi.Lattice d) × Parisi.Spin (Parisi.Lattice d) =>
      q.1 x o) :=
  (continuous_apply o).comp ((continuous_apply x).comp continuous_fst)

private theorem spin_sign_continuous {d : Parisi.Dim} (y : Parisi.Lattice d) :
    Continuous (fun q : Parisi.Disorder d (Parisi.Lattice d) × Parisi.Spin (Parisi.Lattice d) =>
      Parisi.sign (q.2 y)) :=
  sign_continuous.comp ((continuous_apply y).comp continuous_snd)

private theorem ite_zero_continuous {X : Type} [TopologicalSpace X] (c : Prop) [Decidable c]
    {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun q : X => if c then (0 : ℝ) else f q) := by
  by_cases h : c
  · simpa [h] using (continuous_const : Continuous fun _ : X => (0 : ℝ))
  · simpa [h] using hf

private theorem summand_continuous {d : Parisi.Dim} (p : Parisi.Parameters)
    (A : Finset (Parisi.Lattice d)) (x : Parisi.Lattice d) :
    Continuous (fun q : Parisi.Disorder d (Parisi.Lattice d) × Parisi.Spin (Parisi.Lattice d) =>
      q.1 x none * Parisi.sign (q.2 x) + Parisi.coupling p d * ∑ i : Parisi.Axis d,
        (q.1 x (some i) * Parisi.sign (q.2 x) * Parisi.sign (q.2 (x + Parisi.axis i)) +
          if x - Parisi.axis i ∈ A then 0 else
            q.1 (x - Parisi.axis i) (some i) * Parisi.sign (q.2 (x - Parisi.axis i)) *
              Parisi.sign (q.2 x))) := by
  refine ((disorder_at_continuous x none).mul (spin_sign_continuous x)).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => ?_))
  refine (((disorder_at_continuous x (some i)).mul (spin_sign_continuous x)).mul
    (spin_sign_continuous (x + Parisi.axis i))).add ?_
  exact ite_zero_continuous (x - Parisi.axis i ∈ A)
    (((disorder_at_continuous (x - Parisi.axis i) (some i)).mul
      (spin_sign_continuous (x - Parisi.axis i))).mul (spin_sign_continuous x))

public theorem GSEnergyContinuous : Parisi.GSEnergyContinuousStatement := by
  unfold Parisi.GSEnergyContinuousStatement
  intro p d A
  unfold Parisi.localEnergy
  exact continuous_finsetSum A fun x _ => summand_continuous p A x

end Parisi.GibbsSpecification.Proofs
