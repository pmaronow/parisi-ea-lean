module
public import Parisi.Profile.Statements.Arrays

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

theorem profileReplicaMeas_of_replicas (rep : ReplicasStatement) :
    profileReplicaMeasStatement := fun X _ => (rep.1 X).1

theorem profileArrayPointwise_of_entries (rep : ReplicasStatement)
    (entries : profileArrayEntriesStatement) : profileArrayPointwiseStatement := by
  intro V _ C w hw hC σ
  have he := entries V C w hw hC σ
  refine ⟨⟨?_, ?_⟩, fun a => (he a a).2.1.trans (he a a).2.2⟩
  · intro i j
    apply Subtype.ext
    rw [(he i j).2.1, (he j i).2.1]
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg (w x * ·) (mul_comm _ _)
  · intro n a
    simp_rw [show ∀ i j, (profileArray C w σ i j).val = weighted w σ i j from
      fun i j => (he i j).2.1]
    rw [rep.2.2.2.2.2 V w hw σ n a]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

theorem profileArrayMap_of_flatten (rep : profileReplicaMeasStatement)
    (cont : profileArrayContinuousStatement) (flat : profileFlattenMapStatement)
    (mapped : profileMappedLawStatement) : profileArrayMapStatement := by
  intro V _ C P w
  obtain ⟨hm, eq⟩ := mapped V C P w (rep _) (cont V C w)
  exact (flat _ _ P _ hm).trans eq

theorem profileLawFacts_of_array (rep : profileReplicaMeasStatement)
    (cont : profileArrayContinuousStatement) (pt : profileArrayPointwiseStatement)
    (mapped : profileArrayMapStatement) (test : profileSampleIntegralStatement)
    (perm : profileSamplePermStatement) (relab : profileArrayPermStatement)
    (supp : profileArraySupportStatement) : profileLawFactsStatement := by
  intro V _ C P w r hw hr hC
  subst r
  have hc := cont V C w
  have hm := mapped V C P w
  have good := pt V C w hw hC
  have hs := supp V C P w hc hm
  refine ⟨⟨hs.mono ?_, relab V C P w hc hm (perm V P (rep _))⟩, hs.mono ?_, ?_⟩
  · rintro _ ⟨σ, rfl⟩
    exact (good σ).1
  · rintro _ ⟨σ, rfl⟩
    exact (good σ).2
  · intro f
    rw [hm, integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact ((test V P (rep _)).2 _ (f.continuous.comp hc)).2.2

theorem profileSiteLaws_of_facts (facts : profileLawFactsStatement)
    (outside : profileOutsideSumStatement) : profileSiteLawsStatement := by
  intro p V _ _ K i C hK hC
  have hp := facts V C (profileEnsemble p K) (K i) (row K i) (hK.2.1 i) rfl hC
  have hm := facts (Outside i) C (profileEnsemble p (cavityProfile K i))
    (fun x => K i x.val) (row K i) (fun x => hK.2.1 i x.val) (outside V K i hK) hC
  exact ⟨hp.1, hm.1, hp.2.1, hm.2.1, fun f => ⟨hp.2.2 f, hm.2.2 f⟩⟩

end Parisi
