module
public import Parisi.Retention.Statements.Measurable

namespace Parisi.Retention.Proofs

open MeasureTheory

private lemma measurable_replica_sign {V : Type} (k : ℕ) (v : V) :
    Measurable (fun x : Parisi.Profile V × (ℕ → Parisi.Spin V) =>
      Parisi.sign (x.2 k v)) :=
  (measurable_of_countable Parisi.sign).comp
    ((measurable_pi_apply v).comp ((measurable_pi_apply k).comp measurable_snd))

private lemma measurable_coeff {V : Type} (i y : V) :
    Measurable (fun x : Parisi.Profile V × (ℕ → Parisi.Spin V) => x.1 i y) :=
  (measurable_pi_apply y).comp ((measurable_pi_apply i).comp measurable_fst)

private lemma measurable_overlap_site {V : Type} (y : V) :
    Measurable (fun x : Parisi.Profile V × (ℕ → Parisi.Spin V) =>
      Parisi.u x.2 0 1 y) := by
  unfold Parisi.u
  exact (measurable_replica_sign 0 y).mul (measurable_replica_sign 1 y)

public theorem retentionTraceTest : Parisi.retentionTraceTestStatement := by
  unfold Parisi.retentionTraceTestStatement
  intro V _ i
  have hsum : Measurable (fun x : Parisi.Profile V × (ℕ → Parisi.Spin V) =>
      ∑ y : V, x.1 i y * Parisi.u x.2 0 1 y) :=
    Finset.measurable_sum Finset.univ
      (fun y _ => (measurable_coeff i y).mul (measurable_overlap_site y))
  exact (measurable_overlap_site i).mul hsum

end Parisi.Retention.Proofs
