module
public import Parisi.GibbsSpecification.Statements.Range

public section
open Filter
namespace Parisi

theorem gsAdmissible_of_range (hd : GSDirectionsStatement) (hk : GSKernelStatement)
    (hs : GSShortStatement) (hl : GSLocalKernelStatement) (ht : GSTailStatement) :
    GSAdmissibleStatement := by
  intro d
  obtain ⟨hK, hS⟩ := hk d _ _ (hd d).1
  refine ⟨hK, hS, ?_, fun z => tendsto_const_nhds.congr'
    ((hl hs d z).mono fun _ h => h.symm), ht hs d⟩
  exact (eventually_gt_atTop 0).mono fun n hn => (hk d _ _ ((hd d).2 n hn)).1

theorem gsRange_of_short (hc : GSCoordinatesStatement)
    (hk : GSKernelStatement) (hs : GSShortStatement) (hr : GSReflectStatement)
    (hl : GSLocalKernelStatement) (ht : GSTailStatement) (hp : GSReducePairStatement)
    (hm : GSRepeatReadStatement) (hu : GSCutStatement) (hw : GSDeletedStatement) :
    GSRangeStatement :=
  ⟨gsAdmissible_of_range hc.1 hk hs hl ht, hm hp, fun p d n hn ω =>
    ⟨hu hc.1 hs hr hc.2.1 hp p d n hn ω, hw hs p d n hn ω⟩⟩

end Parisi
