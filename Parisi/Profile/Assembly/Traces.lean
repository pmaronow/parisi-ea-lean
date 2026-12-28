module
public import Parisi.Profile.Statements.Traces

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts

theorem profileFixedPair_of_one (rep : ReplicasStatement) (one : profileOnePairStatement) :
    profileFixedPairStatement := by
  intro V _ G i j
  let F : (Fin 1 → Spin V) → ℝ := fun σ => sign (σ 0 i) * sign (σ 0 j)
  have hd : Disjoint (Set.range (fun _ : Fin 1 => (0 : ℕ)))
      (Set.range (fun _ : Fin 1 => (1 : ℕ))) := by
    simp
  have h := rep.2.1 _ G 1 1 _ _ hd F F (one V G 0 i j).1 (one V G 1 i j).1
  change (∫ σ, sign (σ 0 i) * sign (σ 0 j) * (sign (σ 1 i) * sign (σ 1 j))
      ∂(replicas G).toMeasure) =
    (∫ σ, sign (σ 0 i) * sign (σ 0 j) ∂(replicas G).toMeasure) *
    (∫ σ, sign (σ 1 i) * sign (σ 1 j) ∂(replicas G).toMeasure) at h
  rw [(one V G 0 i j).2, (one V G 1 i j).2, ← sq] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun σ => ?_)) h
  exact mul_mul_mul_comm _ _ _ _

theorem profilePairAverage_of_fixed (fixed : profileFixedPairStatement) :
    profilePairAverageStatement := by
  intro p V _ _ K i j
  exact integral_congr_ae (ae_of_all _ fun G => fixed V G i j)

theorem profileMixedTrace_of_expand (rep : profileReplicaMeasStatement)
    (sample : profileSampleIntegralStatement) (cont : profileWeightedContinuousStatement)
    (expand : profileExpandAverageStatement) (pair : profilePairAverageStatement) :
    profileMixedTraceStatement := by
  intro p V _ _ K i j
  have hs := (sample V (profileEnsemble p K) (rep _)).2
  have hc := cont V (K i)
  rw [expand V _ _ _ (hc j).1 (fun k => (hc k).1)
    (fun H hH => ⟨(hs H hH).1, (hs H hH).2.2⟩)]
  simp_rw [pair p V K]

theorem profileQuadraticTrace_of_mixed (rep : profileReplicaMeasStatement)
    (sample : profileSampleIntegralStatement) (cont : profileWeightedContinuousStatement)
    (expand : profileExpandAverageStatement) (mixed : profileMixedTraceStatement) :
    profileQuadraticTraceStatement := by
  intro p V _ _ K i
  have hs := (sample V (profileEnsemble p K) (rep _)).2
  have hc := cont V (K i)
  simp_rw [sq]
  rw [expand V _ _ _ (hc i).2 (fun k => (hc k).1)
    (fun H hH => ⟨(hs H hH).1, (hs H hH).2.2⟩)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (weighted (K i) _ 0 1) (u _ 0 1 j), mixed p V K i j,
    Finset.mul_sum, mul_assoc]

theorem profileSecondLaw_of_site (site : profileSiteLawsStatement)
    (entries : profileArrayEntriesStatement) : profileSecondLawStatement := by
  intro p V _ _ K i C hK hC
  let f : C(Overlaps C.val, ℝ) := ⟨fun R => (R 0 1).val ^ 2, by fun_prop⟩
  have eq := ((site p V K i C hK hC).2.2.2.2 f).1
  refine eq.trans ?_
  change average _ (fun σ => (profileArray C (K i) σ 0 1).val ^ 2) = _
  simp_rw [show ∀ σ, (profileArray C (K i) σ 0 1).val = weighted (K i) σ 0 1 from
    fun σ => (entries V C (K i) (hK.2.1 i) hC σ 0 1).2.1]

theorem profileTraces_of_rows (mixed : profileMixedTraceStatement)
    (quad : profileQuadraticTraceStatement) (law : profileSecondLawStatement) :
    profileTracesStatement := by
  intro p V _ _ _ K C hK hC
  exact ⟨congrArg mean (funext fun i => mixed p V K i i),
    congrArg mean (funext fun i => quad p V K i),
    congrArg mean (funext fun i => (law p V K i C hK (hC i)).symm)⟩

end Parisi
