module
public import Parisi.GibbsSpecification.Statements.Projection

public section
open MeasureTheory
namespace Parisi
open Contracts

theorem gsGaussian_of_product (hd : GSDisplacementStatement) (hi : GSIndexStatement)
    (hv : GSVarianceStatement) (hs : GSRescaleStatement) (hp : GSProductStatement)
    (hz : GSSparseStatement) : GSGaussianStatement :=
  ⟨hp hi hd hv hs, hz hd hv⟩

theorem gsProjectedPair_of_repeated (hc : GSCoordinatesStatement)
    (hr : GSRangeStatement) (he : GSRepeatedStatement) : GSProjectedPairStatement := by
  intro p d n hn w hw
  refine Prod.ext (hr.2.1 p d n w) ?_
  have hi := (hc.2.2.1 p d _ _ ((hc.1 d).2 n hn)).2 w hw
  exact (congrArg SpinGlass.repeatedGibbs hi.symm).trans
    (he p d n hn (gsRead p (gsTorusStep d n) w))

theorem gsProjectedLaw_of_pair (hk : SpinKernelStatement) (hc : GSCoordinatesStatement)
    (hg : GSGaussianStatement) (hp : GSProjectedPairStatement) : GSProjectedLawStatement := by
  intro p d n hn
  let e := gsTorusStep d n
  let μ := SpinGlass.disorderLaw (gsK e) p.t p.γ
  let g := fun w : SpinGlass.Disorder (SpinGlass.Torus d.val n) =>
    (SpinGlass.repeatDisorder w, SpinGlass.repeatedGibbs w)
  let r := gsRepeat (d := d) p (gsSide n hn)
  have hr : Measurable r := (hk.2.2.2 p d (gsSide n hn)).2
  have h := (hc.1 d).2 n hn
  have hm : Measurable (gsRead p e) := (hc.2.2.2.1 p d _ e h).2.1
  calc
    _ = μ.map (gsProject p d ∘ g) :=
      Measure.map_map (hc.2.2.2.2 p d).2.1 SpinGlass.torusJointLaw_map_measurable
    _ = μ.map (r ∘ gsRead p e) :=
      Measure.map_congr ((hg.2 p d _ e).mono fun w hw => hp p d n hn w hw)
    _ = (μ.map (gsRead p e)).map r := (Measure.map_map hr hm).symm
    _ = _ := congrArg (fun ν => Measure.map r ν) (hg.1 p d _ e h)

theorem gsProjection_of_product
    (hk : SpinKernelStatement) (hc : GSCoordinatesStatement)
    (hr : GSRangeStatement) (he : GSEnergyStatement) (hi : GSIndexStatement)
    (hv : GSVarianceStatement) (hs : GSRescaleStatement) (hp : GSProductStatement)
    (hz : GSSparseStatement) : GSProjectionStatement :=
  let g := gsGaussian_of_product hc.2.1 hi hv hs hp hz
  ⟨g, gsProjectedLaw_of_pair hk hc g (gsProjectedPair_of_repeated hc hr he.2)⟩

end Parisi
