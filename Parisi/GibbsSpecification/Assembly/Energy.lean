module
public import Parisi.GibbsSpecification.Statements.Energy

public section
open MeasureTheory Set
namespace Parisi
open Contracts

theorem gsExpanded_of_incidence (hi : GSIncidentSumStatement) (ht : GSBondTermStatement) :
    GSExpandedStatement := by
  intro p d V _ _ e h A ω σ
  have hz (b : SpinGlass.Bond V) (hb : b.val ∉ range (gsPair e)) :
      gsTerm (gsPad p e ω) σ b = 0 := by
    simp only [gsTerm, gsPad, Sum.elim_inl, Function.extend_apply' _ _ _ hb, zero_mul]
  refine (congrArg (· + ∑ x ∈ A, ω x none * sign (σ x))
    (hi d V e h A (gsTerm (gsPad p e ω) σ) hz)).trans ?_
  simp only [ht p d V e h ω σ, sub_add_cancel]

theorem gsRepeated_of_mass (hk : SpinKernelStatement) (he : GSTorusEnergyStatement)
    (hm : GSFiniteMassStatement) : GSRepeatedStatement := by
  intro p d n hn ω
  apply Subtype.ext
  exact (SpinGlass.repeatedGibbs_eq_map_finiteGibbsState
    (gsPad p (gsTorusStep d n) ω)).trans (congrArg
      (fun G : Law (Spin (Torus d (gsSide n hn))) =>
        G.toMeasure.map (fun σ => σ ∘ reduceSide (gsSide n hn))) (hm hk he p d n hn ω))

theorem gsEnergy_of_incidence (hk : SpinKernelStatement) (hd : GSDirectionsStatement)
    (hi : GSIncidentSumStatement) (ht : GSBondTermStatement)
    (hr : GSRegroupStatement) (hm : GSFiniteMassStatement) : GSEnergyStatement :=
  let h := hr (gsExpanded_of_incidence hi ht) hd
  ⟨h.1, gsRepeated_of_mass hk h.2 hm⟩

end Parisi
