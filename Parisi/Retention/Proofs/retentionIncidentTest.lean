module
public import Parisi.Retention.Statements.Measurable

open MeasureTheory

namespace Parisi.Retention.Proofs

open Parisi Parisi.Local

private lemma incidentTest_sign_measurable : Measurable (fun s : Bool => Parisi.sign s) :=
  measurable_of_countable _

private lemma incidentTest_profile_measurable (V : Type) [Fintype V] [DecidableEq V] (i : V) :
    Measurable (fun x : RetentionSiteArgs V i × Spin (Outside i) => x.1.1.1.1) :=
  measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))

private lemma incidentTest_field_measurable (V : Type) [Fintype V] [DecidableEq V] (i : V) :
    Measurable (fun x : RetentionSiteArgs V i × Spin (Outside i) => x.1.1.1.2) :=
  measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))

private lemma incidentTest_coupling_measurable (V : Type) [Fintype V] [DecidableEq V]
    (i : V) (j : Outside i) :
    Measurable (fun x : RetentionSiteArgs V i × Spin (Outside i) => x.1.2 j) :=
  (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

private lemma incidentTest_spin_measurable (V : Type) [Fintype V] [DecidableEq V]
    (i : V) (j : Outside i) :
    Measurable (fun x : RetentionSiteArgs V i × Spin (Outside i) => Parisi.sign (x.2 j)) :=
  incidentTest_sign_measurable.comp ((measurable_pi_apply j).comp measurable_snd)

private lemma incidentTest_term_measurable (p : Parameters) (V : Type) [Fintype V]
    [DecidableEq V] (i : V) (j : Outside i) :
    Measurable (fun x : RetentionSiteArgs V i × Spin (Outside i) =>
      Real.sqrt (p.t * x.1.1.1.1 i j.val) * x.1.2 j * Parisi.sign (x.2 j)) := by
  have hK : Measurable (fun x : RetentionSiteArgs V i × Spin (Outside i) =>
      x.1.1.1.1 i j.val) :=
    (measurable_pi_apply j.val).comp
      ((measurable_pi_apply i).comp (incidentTest_profile_measurable V i))
  exact ((measurable_const.mul hK).sqrt.mul (incidentTest_coupling_measurable V i j)).mul
    (incidentTest_spin_measurable V i j)

private lemma incidentTest_incident_measurable (p : Parameters) (V : Type) [Fintype V]
    [DecidableEq V] (i : V) :
    Measurable (fun x : RetentionSiteArgs V i × Spin (Outside i) =>
      incident p x.1.1.1.1 i x.1.2 x.2) := by
  unfold incident
  exact Finset.measurable_fun_sum _ fun j _ => incidentTest_term_measurable p V i j

public theorem retentionIncidentTest : Parisi.retentionIncidentTestStatement := by
  unfold Parisi.retentionIncidentTestStatement
  intro p V _ _ i
  exact measurable_const.mul
    (Measurable.cosh ((incidentTest_field_measurable V i).add
      (incidentTest_incident_measurable p V i)))

end Parisi.Retention.Proofs
