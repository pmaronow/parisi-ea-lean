module
public import Parisi.ProfileLimit.Statements.Uniform
public import Parisi.ProfileLimit.Statements.Arrays
public import Parisi.Core.Interface
import Mathlib.Order.Filter.AtTopBot.Map

public section
open MeasureTheory Filter Topology
namespace Parisi
open Local Contracts

theorem plimStatistics_of_rows (ht : TorusProfileStatement) (hm : plimMeanConstStatement) :
    plimStatisticsStatement := by
  intro d L
  have hw := (ht ⟨1, 1, zero_lt_one, zero_lt_one⟩ d L).2.2.1
  have hr : ∀ i, row (torusK d L) i = 1 := fun i => (hw i).1
  refine ⟨hr, hm _ _ _ ?_, hm _ _ _ (fun i => (hw i).2.2.1)⟩
  intro i
  rw [hr, sub_self, sq, zero_mul]

theorem plimRegularTori_of_statistics (hg : GeometryStatement) (hs : plimStatisticsStatement)
    (hc : plimCardLimitStatement) (hb : plimThinLimitStatement) :
    plimRegularToriStatement := by
  intro L hv
  refine ⟨fun k i => ((hs k.succPNat (L k.succPNat)).1 i).le,
    hc L (fun d => ((hg d).2.2 (L d)).2.1), ?_, ?_⟩
  · exact tendsto_const_nhds.congr fun k => (hs k.succPNat (L k.succPNat)).2.1.symm
  · exact hb.congr fun k => (hs k.succPNat (L k.succPNat)).2.2.symm

theorem plimSelectedNat_of_domination (ht : TorusProfileStatement)
    (hr : plimRegularToriStatement) (ha : plimArrayStatement) (hd : plimDominationStatement) :
    plimSelectedNatStatement := by
  intro p n hn F L x
  let hv := fun d => (ht p d (L d)).1
  have he := ha p plimUnit (plimTori L hv) (hr L hv) n hn F
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => dist_nonneg) ?_
  intro k
  exact (Real.dist_eq _ _).le.trans (hd p n F k.succPNat (L k.succPNat) (x k.succPNat))

theorem plimSelected_of_nat (hn : plimSelectedNatStatement) (hz : plimZeroBlockStatement) :
    plimSelectedStatement := by
  intro p n F L x
  cases n with
  | zero =>
    exact tendsto_const_nhds.congr fun d =>
      (hz _ (finite p d (L d)) (neighbors (x d)) (rpc (parisiMeasure p)) F).symm
  | succ n =>
    have h := hn p (n+1) (Nat.succ_pos n) F L x
    exact (h.comp OrderIso.pnatIsoNat.tendsto_atTop).congr fun d =>
      congrArg (fun e => plimExpectation p F e (L e) (x e)) (PNat.succPNat_natPred d)

theorem plimNeighborhood_of_selections (hu : UniformLimitsStatement)
    (hd : plimDependentSelectionStatement) (hs : plimSelectedStatement) :
    Targets.torus_neighborhoodStatement := by
  intro p n F ε hε
  let I := fun d : Dim => Σ L : Side, Torus d L
  let r := fun (d : Dim) (i : I d) => plimExpectation p F d i.1 i.2
  let b := lawTest F (rpc (parisiMeasure p))
  have hI : ∀ d, Nonempty (I d) := fun _ => ⟨⟨⟨3, le_rfl⟩, 0⟩⟩
  have hsel : ∀ i : ∀ d, I d, Tendsto (fun d => r d (i d)) atTop (𝓝 b) :=
    fun i => hs p n F (fun d => (i d).1) (fun d => (i d).2)
  have h := (hu.1 I r b (Eventually.of_forall hI)).2 (hd I r b hI hsel)
  exact (h ε hε).mono fun _ hh L x => hh ⟨L, x⟩

end Parisi
