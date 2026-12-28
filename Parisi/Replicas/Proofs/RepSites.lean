module
public import Parisi.Replicas.Statements.Cylinders

namespace Parisi.Replicas.Proofs

private theorem repSites_continuous {V : Type} (A : Finset V) :
    Continuous (Parisi.repSites A) :=
  continuous_pi fun x : A => continuous_apply x.val

private theorem repSites_measurable {V : Type} (A : Finset V) :
    Measurable (Parisi.repSites A) := by
  refine Measurable.of_eval fun x : A => ?_
  exact measurable_pi_apply x.val

private theorem repSites_fiber {V : Type} (A : Finset V) (s : Parisi.Spin A) :
    Parisi.repSites A ⁻¹' {s} = Parisi.cylinder A s := by
  ext σ
  change (Parisi.repSites A σ = s) ↔ ∀ i : A, σ i = s i
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

private theorem cylinder_isClopen {V : Type} (A : Finset V) (s : Parisi.Spin A) :
    IsClopen (Parisi.cylinder A s) := by
  have h := (isClopen_discrete ({s} : Set (Parisi.Spin A))).preimage (repSites_continuous A)
  rwa [repSites_fiber] at h

public theorem RepSites : Parisi.RepSitesStatement := by
  intro V _ A
  refine ⟨repSites_continuous A, repSites_measurable A, fun s => ⟨repSites_fiber A s, ?_⟩⟩
  exact cylinder_isClopen A s

end Parisi.Replicas.Proofs
