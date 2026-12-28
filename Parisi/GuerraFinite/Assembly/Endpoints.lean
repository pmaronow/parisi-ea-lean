module
public import Parisi.GuerraFinite.Statements.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open MeasureTheory
namespace Parisi
open Cascade Contracts

theorem gfEndpointA_of_section (exchange : GFExchangeStatement) (sec : GFSectionAStatement)
    (gaps : GFGapsStatement) (lip : GFRollLipStatement) (root : GFRootMeanStatement)
    (shift : GFShiftStatement) (prod : GFProdSumStatement) (linear : GFLinearValueStatement) :
    GFEndpointAStatement := by
  intro gauss sm mark pw V _ _ _ r p ν q h hq hm ctrl
  have hy := (gaps r p q hq.1).1
  have hl := lip sm r _ _ id hm hy.2 LipschitzWith.id
  obtain ⟨hi, he⟩ := root sm V _ _ 0 hy.1 hl
  obtain ⟨hb, eb⟩ := shift V p h
  obtain ⟨hs, es⟩ := prod _ _ _ _ _ _ hb hi
  rw [exchange pw V _ r h _ hm _ _ ctrl]
  simp_rw [sec gauss sm mark V r p q h _ hq.1 hm]
  rw [gfOuter, integral_sub hs (integrable_const (gfBase h)), es, eb, he, integral_const,
    probReal_univ, one_smul]
  change _ + gfSiteSum (gfScalar (levels ν q) (gfY p q) id) (0 : V → ℝ) - _ = _
  simp only [gfSiteSum, Pi.zero_apply, linear r p ν q hq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

theorem gfEndpointB_of_section (exchange : GFExchangeStatement) (sec : GFSectionBStatement)
    (gaps : GFGapsStatement) (lip : GFRollLipStatement) (term : GFTerminalLipStatement)
    (root : GFRootMeanStatement) (grid : GFGridValueStatement) : GFEndpointBStatement := by
  intro gauss sm mark pw fr V _ _ r p ν q h hq hm ctrl
  have hz := (gaps r p q hq.1).2
  have hl := lip sm r _ _ terminal hm hz.2 term
  obtain ⟨hi, he⟩ := root sm V _ _ h hz.1 hl
  rw [exchange pw V _ r h _ hm _ _ ctrl]
  simp_rw [sec gauss sm mark V r p q h _ hq.1 hm]
  rw [integral_sub hi (integrable_const (gfBase h)), he, integral_const, probReal_univ, one_smul]
  change gfSiteSum (gfScalar (levels ν q) (gfZ p q) terminal) h - _ = _
  simp only [gfSiteSum, grid fr sm r p ν q hq hm, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem gfFinish_of_positive_size : GFFinishStatement := by
  intro N t q m a b L hn h
  rw [le_sub_iff_add_le, le_div_iff₀ hn]
  linarith only [h]

theorem gfAtGrid_of_endpoints (imA : GFImageAStatement) (imB : GFImageBStatement)
    (order : GFCovOrderStatement) (bounds : GFProcessBoundsStatement)
    (cmp : GFIntegratedComparisonStatement) (endA : GFEndpointAStatement)
    (endB : GFEndpointBStatement) (finish : GFFinishStatement) : GFAtGridStatement := by
  intro wi nr fr mark pw gauss sm p V _ _ _ h ν r q hq hm
  have ia := imA V r p q hq.1
  have ib := imB V r p q hq.1
  obtain ⟨_, ho, hd⟩ := order V r p q
  obtain ⟨ca, la⟩ := bounds gauss _ _ _ _ _ (gfDA V p q) ia (fun x => (hd x).1)
  obtain ⟨cb, lb⟩ := bounds gauss _ _ _ _ _ (gfDB V p q) ib (fun x => (hd x).2.1)
  have he := cmp wi nr pw V _ _ r h _ hm _ _ _ _ _ _ (gfCost V p q) ia ib la lb ca cb ho
    (fun x => (hd x).2.2)
  rw [endA gauss sm mark pw V r p ν q h hq hm ca, endB gauss sm mark pw fr V r p ν q h hq hm cb] at he
  exact finish (Fintype.card V) p.t (gfTop q) (moment ν 2) (fixedPressure p h)
    (∑ i, phi p ν (h i)) (gfBase h) (by positivity) he

theorem gfFinite_of_grid (grid : GFAtGridStatement) (wi : WeightedInterpolationStatement)
    (nr : NormalRealizationStatement) (fr : FiniteRecursionStatement)
    (mark : CascadeMarkingStatement) (pw : PoissonWeightsStatement)
    (atom : AtomicApproximationStatement) (gauss : GaussianStatement)
    (sm : ScalarSmoothingStatement) : GuerraFiniteStatement := by
  intro p V _ _ _ h ν fin
  obtain ⟨r, q, hq⟩ := atom.2.1 ν fin
  exact grid wi nr fr mark pw gauss sm p V h ν r q hq (atom.2.2 ν r q hq)

end Parisi
