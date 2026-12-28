module
public import Parisi.RetentionIdentity.Statements.Endpoints

@[expose] public section
open Filter Set Topology
namespace Parisi
open Local

theorem riDomination_of_statistics (stats : riStatisticsStatement) (pos : riPositiveSumStatement)
    (aff : riAffineStatement) : riDominationStatement := by
  intro V _ _ _ K hK a ha f A B hf
  have h := pos V a ha f (fun s => A + B * mean (row (retained K a s))) hf
  rw [aff V a (stats.1 V a ha.1) (fun s => mean (row (retained K a s))) A B,
    stats.2.1 V K hK a ha.1] at h
  exact h

theorem riMeanBound_of_domination (valid : riValidStatement) (dom : riDominationStatement)
    (inc : riIncrementBoundStatement) : riMeanBoundStatement := by
  intro p V _ _ _ K hK
  obtain ⟨B, _, hB⟩ := inc p
  refine ⟨B + B * mean (row K), fun a ha => ?_⟩
  apply dom V K hK a ha (fun s => increment p (retained K a s)) B B
  intro s hs
  let _ : Nonempty s := hs.to_subtype
  simpa only [mul_add, mul_one] using hB s _ (valid V K hK a ha.1 s)

theorem riEndpoints_of_limits (small : riSmallStatement) (sq : riSqueezeStatement)
    (atOne : riPressureOneStatement) (mass : riMassDerivStatement)
    (scale : riScaleDerivativeStatement) (prod : riProductSumStatement) : riEndpointsStatement := by
  intro p V _ _ _ K hK
  refine ⟨sq _ _ (small p V K hK), ?_⟩
  rw [← atOne p V K]
  exact (prod mass scale p V K hK 1 zero_lt_one).continuousAt.continuousWithinAt

theorem riIntegrated_of_limits (ends : riEndpointsStatement) (diff : riDerivativeStatement)
    (bound : riMeanBoundStatement) (integ : riBoundedDerivativeStatement) (ftc : riFTCStatement) :
    riIntegratedStatement := by
  intro p V _ _ _ K hK
  have d := diff p V K hK
  have i := integ _ _ d (bound p V K hK)
  have e := ends p V K hK
  exact ⟨i, ftc _ _ _ d i e.1 e.2⟩

theorem riIntegrated_of_leaves (fin : riFiniteStatement) (stats : riStatisticsStatement)
    (rel : riRelabelStatement) (bounds : riBoundsStatement) (add : riAdditionStatement)
    (scale : riScaleDerivativeStatement) (prod : riProductSumStatement) (diff : riDerivativeStatement)
    (pos : riPositiveSumStatement) (aff : riAffineStatement) (scaled : riScaledMeanStepStatement)
    (small : riSmallStepStatement) (full : riFullMassStepStatement) (sq : riSqueezeStatement)
    (integ : riBoundedDerivativeStatement) (ftc : riFTCStatement) : riIntegratedStatement := by
  have dom := riDomination_of_statistics stats pos aff
  have valid := fin.2.2.2.1
  have lo := small valid (scaled fin.2.2.1) dom bounds.1
  have ends := riEndpoints_of_limits lo sq (full rel.2) add.1 scale prod
  exact riIntegrated_of_limits ends diff (riMeanBound_of_domination valid dom bounds.2) integ ftc

end Parisi
