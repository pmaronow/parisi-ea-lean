module
public import Parisi.Regression.Statements.Tests

public section
namespace Parisi

theorem RegLawRead_of_real (sample : RegSampleSiteStatement) (range : RegRangeStatement)
    (realLaw : RegRealLawStatement) (complexLaw : RegComplexLawStatement) :
    RegLawReadStatement := by
  intro profile rep p C s
  have h := (sample rep p C s).2 (regPlain p s)
  exact complexLaw p C s (range C s) h.2.2.2.1 (realLaw profile rep p C s (range C s) h)

theorem RegTestFacts_of_laws (range : RegRangeStatement) (full : RegFullMeanStatement)
    (readLaw : RegLawReadStatement) (lam : RegLambdaStatement) (sign : RegSignStatement)
    (spin : RegSpinBoundStatement) (word : RegWordBoundStatement)
    (prod : RegBoundProductStatement) : RegTestFactsStatement := by
  intro profile rep p C s n F ω M h
  have r := range C s
  have m := full profile p C s n F M h r
  have l := readLaw profile rep p C s
  have b := spin p C s n F M h r m.2
  have w := word p C s n ω
  exact ⟨⟨m.1, m.2, lam p C s n F h.1 l⟩, b.1, b.2, w,
    prod p C s n F ω M b.2 w, sign p C s n F ω h.1 l⟩

end Parisi
