module
public import Parisi.MomentBound.Statements.Uniform

@[expose] public section
namespace Parisi
open Spatial Contracts Filter

theorem mbAuxiliary_of_children (threshold : MbThresholdStatement) (self : MbSelfStatement)
    (close : MbCloseStatement) : MbAuxiliaryStatement := by
  intro odd chain level kernel geo p
  obtain ⟨C, _, hc, _, hit, _⟩ := odd p
  have hk : 130 ≤ 6*C+130 := le_add_of_nonneg_left (by positivity)
  refine ⟨6*C+130+10, by positivity, ?_⟩
  refine (hit.and (chain.2.1.and ((chain.2.2 p).and
    ((level p).and (threshold _ hk))))).mono ?_
  intro d hd L m hm
  obtain ⟨test, splitFact, high, gradBound, margin⟩ := hd
  obtain ⟨hη, hg, hp⟩ := margin m hm
  have hsmall := (Real.sqrt_le_sqrt (gradBound L).2.2).trans hg
  obtain ⟨hM, hstep⟩ := self geo p C d L m hc (kernel p d L) (splitFact L)
    (high L .auxiliary) (test L) hm hsmall
  exact ⟨hp, close _ d m _ hk hm.1 hM hη hstep⟩

theorem mbNeighbors_of_children (aux : MbAuxiliaryStatement) (units : MbUnitStatement)
    (even : MbEvenStatement) (transfer : MbTransferStatement) (combine : MbCombineStatement)
    (odd : OddIterationStatement) (chain : LocalChainStatement) (level : AuxLevelStatement)
    (star : StarGeometryStatement) (pin : PinSeriesStatement) (kernel : AuxKernelStatement)
    (geo : GeometryStatement) : MbNeighborsStatement := by
  intro p
  obtain ⟨J, hj, ha⟩ := aux odd chain level kernel geo p
  obtain ⟨C, hc, hl, _⟩ := pin p
  refine ⟨J+36*C+1, by positivity, (ha.and (even star p)).mono ?_⟩
  intro d hd L m hm
  obtain ⟨range, hmom⟩ := hd.1 L m hm
  have ht := transfer geo p C d L m (kernel p d L) (fun i => hl d L i _)
    (hd.2 L m (units d L) hm.1 range)
  exact combine J C d m (fun i => mbM p d L i m) hj hc hm.1 hmom ht

theorem mbMoment_of_neighbors (neighbors : MbNeighborsStatement) (chain : LocalChainStatement)
    (extendFact : MbExtendStatement) : MomentBoundStatement := by
  intro p
  obtain ⟨I, hi, h⟩ := neighbors p
  refine ⟨I+4, by positivity, (h.and (chain.2.2 p)).mono ?_⟩
  intro d hd L
  exact extendFact p I d L hi (hd.2 L) (hd.1 L)

end Parisi
