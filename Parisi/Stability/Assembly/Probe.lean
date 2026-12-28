module
public import Parisi.Stability.Statements.Probe
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

theorem stabilityMeanField_of_parts
    (diff : stabilityMeanDerivativeStatement) (slope : stabilityMeanSlopeStatement) :
    stabilityMeanFieldStatement := by
  intro p V _ _ f hf
  obtain ⟨hd, he⟩ := diff V f (fun i => (hf i).1)
  refine ⟨hd, ?_, ?_⟩
  · rw [he]
    exact slope V (fun i => deriv (f i)) (fun i => (hf i).2.1)
  · exact (integrable_finsetSum Finset.univ (f := f)
      (fun i _ => (hf i).2.2)).div_const (Fintype.card V : ℝ)

theorem stabilitySiteField_of_evaluation : stabilitySiteFieldStatement := by
  intro profile cavity p C V _ _ _ K valid rows i
  obtain ⟨_, gram, _, _, _, hi, _, hint, _⟩ := (profile p V K C valid rows).1 i
  obtain ⟨_, _, _, evenF, hd, hb, hl⟩ :=
    (cavity.1 p C.val C.property).2 (minusLaw p C K i) gram
  refine ⟨?_, ?_, hint⟩
  · rw [funext hi]
    exact hd
  · rw [funext hi]
    refine ⟨fun x => ?_, hb, hl⟩
    have hn := deriv_comp_neg (Cascade.cavityI p (minusLaw p C K i)) x
    rw [funext evenF] at hn
    simpa only [neg_neg] using (congrArg Neg.neg hn).symm

theorem stabilityBarField_of_parts
    (site : stabilitySiteFieldStatement) (avg : stabilityMeanFieldStatement) :
    stabilityBarFieldStatement := by
  intro profile cavity p C V _ _ _ K valid rows
  exact avg p V (siteI p K) (site profile cavity p C V K valid rows)

theorem stabilitySquareBound_of_parts
    (probe : stabilityProbeDataStatement) (prod : stabilityProbeProductsStatement)
    (square : stabilitySquareIntegralStatement) : stabilitySquareBoundStatement := by
  intro sens p C V _ _ _ K K' vk vk' r r' hf hg
  let ψ := stabilityProbe (barI p K) (barI p K')
  have ha : stabilityAdmissible ψ := probe _ _ hf.2.1 hg.2.1
  obtain ⟨hint, hsq⟩ := square p (barI p K) (barI p K')
    (prod p ψ _ ha hf.2.1) (prod p ψ _ ha hg.2.1)
  obtain ⟨left, bound⟩ := (sens p V C K K' vk vk' r r').2.2 ψ ha.1 ha.2.1
  have right := ((sens p V C K' K vk' vk r' r).2.2 ψ ha.1 ha.2.1).1
  refine ⟨ha, hint, ?_⟩
  rw [hsq, ← right, ← left]
  exact bound

theorem stabilitySquare_of_parts
    (bar : stabilityBarFieldStatement) (bound : stabilitySquareBoundStatement) :
    stabilitySquareStatement := by
  intro sens profile cavity p C V _ _ _ K K' vk vk' r r'
  have hf := bar profile cavity p C V K vk r
  have hg := bar profile cavity p C V K' vk' r'
  exact ⟨fun x => (hg.1 x).hasDerivAt.sub (hf.1 x).hasDerivAt,
    bound sens p C V K K' vk vk' r r' hf hg⟩

end Parisi
