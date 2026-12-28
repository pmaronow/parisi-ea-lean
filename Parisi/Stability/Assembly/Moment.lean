module
public import Parisi.Stability.Statements.Moment

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

theorem stabilityFullEntry_of_parts
    (coordinate : stabilityCoordinateStatement) (rowEntry : stabilityRowEntryStatement)
    (meas : stabilityPairMeasurableStatement) (integr : stabilityPairIntegrableStatement) :
    stabilityFullEntryStatement := by
  intro profile p C D rows i
  have hw := rowEntry C D i (rows i)
  have hm := meas D.V (fun s => ∑ j, D.K i j * (sign (s.1 j) * sign (s.2 j)))
  obtain ⟨inner, outer⟩ := integr D.V (profileEnsemble p D.K) (D.K i) C
    (fun σ => (hw σ).1) hm
  refine ⟨inner, outer, ?_⟩
  let f : C(Overlaps C.val, ℝ) := ⟨fun R => (R 0 1).val, (coordinate C).1⟩
  have test := (((profile p D.V D.K C D.valid rows).1 i).2.2.2.2.1 f).1
  have he : (fun σ => f (fun j k => clip C (weighted (D.K i) σ j k))) =
      (fun σ => weighted (D.K i) σ 0 1) := funext fun σ => (hw σ).2
  rw [he] at test
  exact test

theorem stabilityEnclosedEntry_of_parts
    (box : stabilityEncloseStatement) (marg : stabilityMarginalStatement)
    (momentReg : stabilityMomentRegularStatement) : stabilityEnclosedEntryStatement := by
  intro classification weak C Y
  have he : ∀ ν, stabilityEntry C (enclosed C ν) = moment ν 1 := fun ν =>
    ((box C).2 (rpc ν)).trans (marg.2.2 ν (rpc ν) (classification.1 ν).1)
  refine ⟨?_, he⟩
  simp only [he]
  exact (momentReg weak).2 Y

theorem stabilityEntryLimit_of_parts
    (coordinate : stabilityCoordinateStatement) (finite : stabilityFullEntryStatement)
    (limit : stabilityEnclosedEntryStatement) : stabilityEntryLimitStatement := by
  intro profile classification weak p C D Y reg mix
  let f : C(Law (Overlaps C.val) × Law (Overlaps C.val), ℝ) :=
    ⟨fun z => stabilityEntry C z.1, (coordinate C).2.2.comp continuous_fst⟩
  have h := mix f
  change Tendsto (fun n => mean (fun i => stabilityEntry C (fullLaw p C (D n).K i)))
    atTop (𝓝 (∫ ν, stabilityEntry C (enclosed C ν) ∂Y.toMeasure)) at h
  have hf := fun n i => (finite profile p C (D n) (reg.1 n) i).2.2
  simp only [hf, (limit classification weak C Y).2] at h
  exact h

theorem stabilityComplementLimit_of_entry
    (entry : stabilityEntryLimitStatement) : stabilityComplementLimitStatement := by
  intro sens profile classification weak p C D Y reg mix
  have he := entry profile classification weak p C D Y reg mix
  have hd : Tendsto (fun n => Real.sqrt (defect (D n).K)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using reg.2.2.1.sqrt
  have herr : Tendsto (fun n => stabilityComplement p (D n) - stabilityEmpirical p (D n))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      (sens p (D n).V C (D n).K (D n).K (D n).valid (D n).valid (reg.1 n) (reg.1 n)).2.1) hd
  simpa only [sub_add_cancel, zero_add] using herr.add he

end Parisi
