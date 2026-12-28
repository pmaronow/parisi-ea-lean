module
public import Parisi.GuerraFinite.Statements.Cuts

public section
open MeasureTheory Filter Topology
namespace Parisi
open Cascade Contracts

theorem gfCutValue_of_list (law : GFListLawStatement) (cut : GFCutIntegralStatement) :
    GFCutValueStatement := by
  intro normal X Ω _ _ _ _ μ H C im ν _ s hs
  obtain ⟨psd, eq⟩ := law normal X Ω s μ H C im (fun i => i.val)
  refine ⟨psd, Eq.trans ?_ (eq (gfCutMass ν s))⟩
  unfold gfExpected gfExp gfListLog
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    congrArg Real.log ((cut X ν s hs).2.2.2 (fun x => Real.exp (H ω x))))

theorem gfCutComparison_of_limits (val : GFCutValueStatement) (cut : GFCutIntegralStatement)
    (exhaust : GFExhaustStatement) : GFCutComparisonStatement := by
  classical
  intro cmp normal X Ω T _ _ _ _ _ μ ρ _ _ A B C E D imA imB limA limB order diag ν _
  obtain ⟨s, hp, hall⟩ := exhaust X ν
  apply le_of_tendsto_of_tendsto' (limA ν s hp hall) ((limB ν s hp hall).add_const (D/2))
  intro n
  obtain ⟨pa, ea⟩ := val normal X Ω μ A C imA ν (s n) (hp n)
  obtain ⟨pb, eb⟩ := val normal X T ρ B E imB ν (s n) (hp n)
  obtain ⟨_, hn, ht, _⟩ := cut X ν (s n) (hp n)
  rw [ea, eb]
  exact cmp ↥(s n) (gfCutMass ν (s n)) hn (ht.symm ▸ zero_lt_one) _ _ pa pb
    (fun i j => order i.val j.val) D (fun i => diag i.val)

end Parisi
