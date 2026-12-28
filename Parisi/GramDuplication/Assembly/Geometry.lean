module
public import Parisi.GramDuplication.Statements.Geometry
public import Parisi.GramDuplication.Statements.Extension
public import Parisi.GramDuplication.Assembly.Pivot

public section
open MeasureTheory OAI.IsingPerceptron
namespace Parisi.GramDuplication

theorem inclusion : InclusionStatement := by
  unfold InclusionStatement realArray
  fun_prop

theorem diagonal_of_psd (psd : BlockPSDStatement) : DiagonalStatement := by
  intro P hP hd
  filter_upwards [hP.1, hd] with R hR hdiag
  exact ⟨psd R hR, hdiag⟩

theorem exchange : ExchangeStatement := by
  intro P hP e _
  have mp := preserving P hP e
  have hm : Measurable realArray := inclusion
  refine ⟨hm.aemeasurable, (hm.comp mp.measurable).aemeasurable, ?_⟩
  exact (congrArg (fun μ : Measure Arr => μ.map realArray) mp.map_eq.symm).trans
    (Measure.map_map hm mp.measurable)

theorem pair_of_inputs (extn : ExtendStatement) (pivot : PivotStatement)
    (diag : DiagonalStatement) : PairStatement := by
  intro P hP
  exact gg_pair_nonnegative_ae inclusion (pivot P hP.1 (extn P hP.2.2))
    zero_le_one (diag P hP.1 hP.2.1)

theorem triple_of_inputs (extn : ExtendStatement) (pivot : PivotStatement)
    (diag : DiagonalStatement) : TripleStatement := by
  intro P hP
  exact gg_ultrametric_ae inclusion (exchange P hP.1) (pivot P hP.1 (extn P hP.2.2))
    zero_le_one (diag P hP.1 hP.2.1)

theorem geometry_of_pair_triple (inj : InjectionStatement) (spread : SpreadStatement)
    (pair : PairStatement) (triple : TripleStatement) : GeometryStatement := by
  intro P hP
  have hall := spread P (inj P (exchange P hP.1) 2) hP.2.1 (pair P hP)
  exact hall.and (triple P hP)

end Parisi.GramDuplication
