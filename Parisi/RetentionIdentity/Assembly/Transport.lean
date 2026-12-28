module
public import Parisi.RetentionIdentity.Statements.Transport

@[expose] public section
open MeasureTheory
namespace Parisi
open Local

theorem riTransport_of_partition (hint : riLogIntStatement) (noise : riNoiseStatement)
    (part : riPartitionStatement) : riTransportStatement := by
  intro V W _ _ _ _ p e K
  obtain ⟨d, hd⟩ := part V W p e K
  have mp := noise _ _ d
  have hi := hint V p (fun i j => K (e i) (e j))
  unfold riD
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hi.aestronglyMeasurable)]
  exact integral_congr_ae (ae_of_all _ fun z => congrArg Real.log (hd z))

theorem riFull_of_transport (tr : riTransportStatement) : riFullStatement := by
  intro p V _ _ K
  let e : (Finset.univ : Finset V) ≃ V := Equiv.subtypeUnivEquiv Finset.mem_univ
  have eq : retained K 1 Finset.univ = fun i j => K (e i) (e j) := by
    funext i j
    exact div_one _
  rw [eq]
  exact tr _ V p e K

theorem riRelabel_of_leaves (fin : riFiniteStatement) (edge : riEdgeEquivStatement)
    (col : riColumnStepStatement) (noise : riNoiseStatement) (part : riPartitionStepStatement)
    (erase : riErasedStepStatement) : riRelabelStatement := by
  have tr := riTransport_of_partition fin.1 noise (part (col edge))
  exact ⟨erase tr, riFull_of_transport tr⟩

end Parisi
