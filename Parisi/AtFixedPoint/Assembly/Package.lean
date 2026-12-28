module
public import Parisi.AtFixedPoint.Assembly.Root
public import Parisi.AtFixedPoint.Statements.Signs
public import Parisi.Packages.Interface

@[expose] public section
namespace Parisi.AtFixedPoint

theorem rootSigns_of_ratios (hField : FieldAverageStatement)
    (hAvg : NormalizedAverageAdapterStatement) (hRatio : StrictRatioStatement) :
    RootSignsStatement := by
  intro p q hq s
  have hd : 0 < p.γ + p.t * s.val :=
    add_pos_of_pos_of_nonneg p.hγ (mul_nonneg p.ht.le s.property.1)
  have he := congrArg (fun x : ℝ => x / (p.γ + p.t * q.val)) hq.2
  constructor
  · intro hs
    exact (div_lt_div_iff_of_pos_right hd).mp
      (((hRatio p hs).trans_eq he).trans_le (hAvg hField p hs.le))
  · intro hs
    exact (div_lt_div_iff_of_pos_right hd).mp
      (((hAvg hField p hs.le).trans_eq he.symm).trans_lt (hRatio p hs))

theorem output_of_unique_signs (hUnique : Targets.fixedPoint_uniqueStatement)
    (hSigns : RootSignsStatement) : Contracts.AtFixedPointStatement :=
  ⟨hUnique, fun p => hSigns p (fixedPoint p) (hUnique p).1⟩

theorem package_of_leaves (hField : FieldAverageStatement)
    (hRoot : InteriorRootAdapterStatement) (hAvg : NormalizedAverageAdapterStatement)
    (hRatio : StrictRatioStatement) : Contracts.AtFixedPointPackageStatement :=
  fun _ => output_of_unique_signs (fixedPoint_unique_of_adapters hField hRoot)
    (rootSigns_of_ratios hField hAvg hRatio)

end Parisi.AtFixedPoint
