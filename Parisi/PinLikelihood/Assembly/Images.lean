module
public import Parisi.PinLikelihood.Statements.Images
public import Parisi.PinLikelihood.Assembly.Rows

public section
open MeasureTheory
namespace Parisi
open Local

theorem plMatch_of_gram (gram : plGramStatement) : plMatchStatement := by
  intro I J K _ _ _ A D f g h hf hg
  have ef : f = (fun z i => lin (A i) z) := funext fun z => funext fun i => (hf z i).symm
  have eg : g = (fun z i => lin (D i) z) := funext fun z => funext fun i => (hg z i).symm
  rw [ef, eg]
  refine ⟨?_, ?_, gram I J K A D h⟩ <;> unfold lin <;> fun_prop

theorem plPairLaw_of_rows (matchLaw : plMatchStatement) (rules : plLinRulesStatement)
    (rows : plRowGramStatement) (ev : plPairRowsEvalStatement) (cov : plPairGramStatement) :
    plPairLawStatement := by
  intro p d L B
  obtain ⟨h, k⟩ := ev rules p d L B
  exact matchLaw _ _ _ (plJointRows p B) (plFreshRows p B) _ _
    (cov rules rows (plVarianceNonneg_of_rows rows) p d L B) h k

theorem plNoiseLaw_of_rows (matchLaw : plMatchStatement) (rules : plLinRulesStatement)
    (rows : plRowGramStatement) (scales : plScalesStatement) (ev : plNoiseEvalStatement)
    (ff : plFieldGramStatement) (fe : plMixedGramStatement) : plNoiseLawStatement := by
  intro p d L B
  obtain ⟨h, k⟩ := ev rules p d L B
  refine matchLaw _ _ _ (plTRows p B) (plRRows p B) _ _ ?_ h k
  have symm (x y : Noise (Torus d L)) : lin x y = lin y x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rintro (y|e) (w|f)
  · exact ff rules rows (plVarianceNonneg_of_rows rows) scales p d L B y w
  · exact fe rules plRowSupport p d L B y f
  · rw [symm (plTRows p B (.inr e)), symm (plRRows p B (.inr e))]
    exact fe rules plRowSupport p d L B w e
  · rfl

end Parisi
