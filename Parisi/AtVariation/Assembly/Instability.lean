module
public import Parisi.AtVariation.Statements.Instability

@[expose] public section
namespace Parisi.AtVariation

theorem strictInput_of_fixedPoint (hFixed : Contracts.AtFixedPointStatement)
    (hIntegral : StabilityIntegralStatement) : StrictInputStatement := by
  intro p hgt
  have hq := (hFixed.1 p).1
  refine ⟨hq, ?_⟩
  rw [(hIntegral p (fixedPoint p)).2.2]
  exact hgt

theorem instability_of_adapter (hInput : StrictInputStatement)
    (hAdapter : InstabilityAdapterStatement) : InstabilityStatement := by
  intro p hPair hgt
  obtain ⟨hq, hStrict⟩ := hInput p hgt
  exact hAdapter p (fixedPoint p) hq hStrict (parisiMeasure p) hPair

end Parisi.AtVariation
