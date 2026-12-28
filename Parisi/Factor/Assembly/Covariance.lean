module
public import Parisi.Factor.Statements.Covariance

@[expose] public section
open MeasureTheory
namespace Parisi
open Local

theorem faPathBound_of_center (eval : faEvaluateStatement) (center : faLinCenterStatement) :
    faPathBoundStatement := by
  intro V _ _ n K F θ P W hw ω
  let v := faU n ω.2
  unfold faPeak maxVal
  refine Finset.le_sup'_of_le _ (Finset.mem_univ v) ?_
  rw [← center V P W hw (faCoeff K F θ v) (faX ω)]
  apply le_of_eq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [faCoeff, v, eval V n K F i ω.2, mul_assoc]

theorem faCovMax_of_path (center : faCenteringStatement) (signed : faSignedSumStatement)
    (path : faPathBoundStatement) (dom : faDominateStatement) : faCovMaxStatement := by
  intro V _ _ p n K F Q P W hj hs hw θ hpeak
  let H (i : V) (ω : FaSample V) :=
    faValue K F i ω.2 * (W (faX ω) i - ∫ z, W z i ∂P.toMeasure)
  have hh (i : V) : Integrable (H i) Q.toMeasure ∧
      faRealCov Q K F W i = ∫ ω, H i ω ∂Q.toMeasure := by
    obtain ⟨⟨hm, B, hb⟩, hi, _⟩ := hs i
    exact center _ _ Q P faX (fun ω => faValue K F i ω.2) (fun x => W x i) hj.2.2.1
      ⟨hm.comp measurable_snd, B, fun ω => hb ω.2⟩ hi (hw i).2
  obtain ⟨hint, he⟩ := signed V _ Q (faRealCov Q K F W) H hh
  rw [he]
  exact dom _ _ Q P faX _ _ hj.2.2.1 hint hpeak (path V n K F θ P W hw)

end Parisi
