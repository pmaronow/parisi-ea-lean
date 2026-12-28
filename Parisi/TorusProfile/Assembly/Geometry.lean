module
public import Parisi.TorusProfile.Statements.Rows
public import Parisi.Core.Interface

public section
namespace Parisi
open Contracts

theorem tpValid_of_graph (graph : GeometryStatement) (valid : tpValidFromGraphStatement) :
    tpValidStatement := by
  intro d L
  exact valid d L ((graph d).2.2 L).1

theorem tpBonds_of_steps (graph : GeometryStatement) (valid : tpValidStatement)
    (liftAxes : tpLiftAxesStatement) (step : tpStepEntryStatement)
    (cover : tpCoverStepsStatement) (outside : tpOutsideStatement) : tpBondsStatement := by
  intro d L
  obtain ⟨hd, size, _, neighborsAt, _, _, _, unique⟩ := (graph d).2.2 L
  have nbr : TPNeighbors d L := fun x => (neighborsAt x).2
  obtain ⟨b, hb⟩ := liftAxes d L hd nbr
  have inj : Function.Injective b := by
    intro q r h
    apply unique
    exact (hb q).symm.trans ((congrArg Subtype.val h).trans (hb r))
  refine ⟨b, ⟨hb, inj, step d L b (valid d L) nbr hb,
    outside d L b (valid d L) nbr (cover d L b hb)⟩, ?_⟩
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod, size]
  exact congrArg (L.val ^ d.val * ·) (Fintype.card_fin d.val)

theorem tpRows_of_action (graph : GeometryStatement) (rep : ReplicasStatement)
    (valid : tpValidStatement) (action : tpRowActionStatement) (mass : tpRowMassStatement)
    (square : tpRowSquareStatement) (win : tpRowWindowStatement) : tpRowsStatement := by
  intro d L x
  have nbr := ((graph d).2.2 L).2.2.2.1
  have act := action d L (fun y => (nbr y).2) x
  have row := mass d L x (nbr x).1 act
  have col : (∑ y, torusK d L y x) = 1 :=
    (Finset.sum_congr rfl (fun y _ => (valid d L).1 y x)).trans row
  have raw := (rep.2.2.2.1 (Torus d L) (neighbors x)).2.2.2
  exact ⟨row, col, square d L x row, win d L x (nbr x).1 act raw⟩

end Parisi
