module
public import Parisi.CorrelationAlgebra.Statements.Expectations
public import Parisi.Vendor.Spin.SpinGlassOrder.Gibbs

namespace Parisi.CorrelationAlgebra.Proofs

open MeasureTheory

private theorem measurable_corrAlgMean (V : Type) (x : V) :
    Measurable (fun G : Parisi.Law (Parisi.Spin V) => Parisi.corrAlgMean G x) :=
  (SpinGlass.magnetization_stronglyMeasurable x).measurable

private theorem measurable_twoPoint (V : Type) (x y : V) :
    Measurable (fun G : Parisi.Law (Parisi.Spin V) => Parisi.twoPoint G x y) :=
  (SpinGlass.twoPoint_stronglyMeasurable x y).measurable

public theorem corrAlgPolynomial : Parisi.corrAlgPolynomialStatement := by
  intro V _ x y c
  have hT := measurable_twoPoint V x y
  have hx := measurable_corrAlgMean V x
  have hy := measurable_corrAlgMean V y
  cases c with
  | same =>
    show Measurable fun G : Parisi.Law (Parisi.Spin V) => Parisi.twoPoint G x y ^ 2
    exact hT.pow_const 2
  | share =>
    show Measurable fun G : Parisi.Law (Parisi.Spin V) =>
      Parisi.twoPoint G x y * Parisi.corrAlgMean G x * Parisi.corrAlgMean G y
    exact (hT.mul hx).mul hy
  | separate =>
    show Measurable fun G : Parisi.Law (Parisi.Spin V) =>
      Parisi.corrAlgMean G x ^ 2 * Parisi.corrAlgMean G y ^ 2
    exact (hx.pow_const 2).mul (hy.pow_const 2)

end Parisi.CorrelationAlgebra.Proofs
