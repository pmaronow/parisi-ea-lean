module
public import Parisi.CascadeMarking.Statements.Prefix

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade OAI.IsingPerceptron
namespace Parisi.CascadeMarking

theorem measurable_writeMark {T : Type} [MeasurableSpace T] (r i : ℕ) :
    Measurable (writeMark (T := T) r i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j.val = i
  · simpa only [writeMark, ite_eq_left h] using
      (measurable_snd : Measurable (fun p : (Fin r → T) × T => p.2))
  · simpa only [writeMark, ite_eq_right h, Function.comp_def] using
      ((measurable_pi_apply j).comp (measurable_fst (β := T)) :
        Measurable (fun p : (Fin r → T) × T => p.1 j))

theorem step_of_mean (means : MeanBoundStatement) (cost : ReadCostStatement) : StepStatement := by
  intro r T _ b μ X hb hx g i hg hn he K hk
  obtain ⟨C, hc⟩ := means T (μ i.val) (b i.val) (hb.2 i) (g i) hg hn he
  refine ⟨K + C, fun s => ?_⟩
  have hv := measurable_backwardValue r b μ (measurable_writeMark r) hx (i.val+1)
  have hm := hv.comp ((measurable_writeMark r i.val).comp
    ((measurable_const (a := s)).prodMk (measurable_id (α := T))))
  have h := hc (K + prefixCost g i.val s)
    (fun a => value r b μ X (i.val+1) (writeMark r i.val (s,a))) hm (by
      intro a
      simpa only [cost r T g i s a, add_assoc] using hk (writeMark r i.val (s,a)))
  refine ⟨h.1, ?_⟩
  rw [add_right_comm, value, backwardValue_step r b μ _ _ i.isLt]
  exact h.2

theorem prefix_of_step (step : StepStatement) : PrefixStatement := by
  intro r T _ b μ X hb h
  obtain ⟨hx, A, g, hg, hbound⟩ := h
  have grow (i : Fin r) :=
    step r T b μ X hb hx g i (hg i).1 (hg i).2.1 (hg i).2.2
  have bound (k : ℕ) (hk : k ≤ r) :
      ∃ K : ℝ, ∀ s, |value r b μ X k s| ≤ K + prefixCost g k s := by
    induction hk using Nat.decreasingInduction with
    | self =>
      refine ⟨A, fun s => ?_⟩
      rw [value, backwardValue_terminal r b μ _ _ le_rfl]
      simpa only [prefixCost, Fin.isLt, ite_true] using hbound s
    | of_succ i hi ih =>
      obtain ⟨K, hk⟩ := ih
      obtain ⟨L, hl⟩ := grow ⟨i,hi⟩ K hk
      exact ⟨L, fun s => (hl s).2⟩
  intro i hi s
  obtain ⟨K, hk⟩ := bound (i+1) hi
  obtain ⟨_, hl⟩ := grow ⟨i,hi⟩ K hk
  exact (hl s).1

theorem transition_of_prefix (pref : PrefixStatement) (read : ReadRecStatement)
    (sweepAll : SweepStatement) : TransitionStatement := by
  intro r T _ b μ X hb h
  have hu := measurable_writeMark (T := T) r
  have hv : ∀ i, Measurable (value r b μ X i) :=
    measurable_backwardValue r b μ hu h.1
  have hstop : stoppedUpdate r (writeMark (T := T) r) = writeMark r := by
    funext i p j
    by_cases hi : i < r
    · simp only [stoppedUpdate, ite_eq_left hi]
    · have hne : j.val ≠ i := fun eq => hi (eq ▸ j.isLt)
      simp only [stoppedUpdate, ite_eq_right hi, writeMark, ite_eq_right hne]
  refine ⟨hv, hu, fun i => (((hv (i+1)).comp (hu i)).sub ((hv i).comp measurable_fst)).exp,
    ?_, ?_, backwardValue_terminal r b μ _ _ le_rfl⟩
  · have hm := backwardValue_multiplier_moment_admissible r b μ (writeMark r) X
      (fun i hi => (hb.2 ⟨i,hi⟩).1) (pref r T b μ X hb h)
    rw [hstop] at hm
    exact hm
  · intro s
    simpa only [value, backwardValue, Nat.sub_zero, Nat.zero_add, sweepAll r T s] using
      read r T (Fin r → T) b μ (writeMark r) X s

end Parisi.CascadeMarking
