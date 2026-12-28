module
public import Parisi.CascadeMarking.Statements.Evaluation

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade Parisi.Contracts
namespace Parisi.CascadeMarking

theorem project_of_measurable : ProjectStatement := by
  intro r T _ b μ hm
  have hw : MeasurePreserving (weights (cut r b)) (forestLaw (cut r b)).toMeasure
      (weightLaw (cut r b)).toMeasure := ⟨hm, rfl⟩
  exact hw.prod (MeasurePreserving.id (markLaw (cut r μ)).toMeasure)

theorem extendedLog_of_ratio (pack : PackingStatement) (transition : TransitionStatement)
    (join : JoinStatement) (proj : ProjectStatement) (identify : RatioStatement)
    (evaluate : NoiseLogStatement) (transfer : ChangeLawStatement) : ExtendedLogStatement := by
  intro weightsLaw r T _ _ b μ X hb hx hm hs
  obtain ⟨P, hw⟩ := pack r b
  have ready := transition r T b μ X hb hx
  have hj := join r T b μ P
  have hwts := weightsLaw r (cut r b) hb
  have hp := proj r T b μ hwts.1
  let s : Fin r → T := fun _ => Classical.ofNonempty
  have he := identify r T b μ X hb ready s P hw hj hwts.2.1 (hp.quasiMeasurePreserving.ae hs)
  obtain ⟨hi, hv⟩ := evaluate r T b μ X hb ready s
  have ht := transfer _ _ _ _ _ _ _ _ hp hj
    (fun p => Real.log (markedSum X p.1 p.2)) (fun t => Real.log (ratio r b μ X s t))
    hm.log hi (he.mono fun _ h => congrArg Real.log h)
  exact ⟨ht.1, ht.2.trans hv⟩

theorem emptyLog : EmptyLogStatement := by
  intro T _ m ν X
  have he (p : Law (Branches 0) × Marks 0 T) :
      Real.log (markedSum X p.1 p.2) = X Fin.elim0 := by
    have hp (α : Branches 0) : pathMarks α p.2 = Fin.elim0 := Subsingleton.elim _ _
    simp [markedSum, hp]
  simp only [Evaluates, he, markRec]
  unfold markedLaw
  exact ⟨integrable_const _, by simp⟩

theorem exists_extension {E : Type} {r : ℕ} (f : Fin (r+1) → E) :
    ∃ g : ℕ → E, cut (r+1) g = f := by
  refine ⟨fun i => if h : i < r+1 then f ⟨i,h⟩ else f 0, ?_⟩
  funext i
  simp [cut, i.isLt]

theorem log_of_extended (ext : ExtendedLogStatement) (zero : EmptyLogStatement) : LogStatement := by
  intro pw r m hb T _ ν X hx hm hs
  cases r with
  | zero => exact zero T m ν X
  | succ n =>
    have : Nonempty T := nonempty_of_isProbabilityMeasure (ν 0).toMeasure
    obtain ⟨b, rfl⟩ := exists_extension m
    obtain ⟨μ, rfl⟩ := exists_extension ν
    exact ext pw (n+1) T b μ X hb hx hm hs

theorem marking_of_moments (moments : MomentsStatement) (logs : LogStatement)
    (pw : PoissonWeightsStatement) : CascadeMarkingStatement := by
  intro r m hb T _ ν X hx
  obtain ⟨hm, hs, hi, hr⟩ := moments r m T ν X hx
  exact ⟨hs, hi, hr, logs pw r m hb T ν X hx hm hs⟩

end Parisi.CascadeMarking
