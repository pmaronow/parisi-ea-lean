module
public import Parisi.PinProducts.Statements.Likelihood

public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

theorem PPLift_of_truncation (density : PPDensityStatement) (clip : PPClippedStatement)
    (inc : PPIncreasingStatement) (lim : PPSignedLimitStatement) : PPLiftStatement := by
  intro p i d L B facts hG F W hF bound hW iW
  obtain ⟨hP, hU, pos, iU⟩ := density p d L B facts
  let : IsProbabilityMeasure (ambient d L) := hP
  let U := fun e : Env d L => likelihood p B e.1
  let V := fun e : Env d L => W e.1
  let μ := (iid (Features (Torus d L))).toMeasure
  have hV : Measurable V := hW.1.comp measurable_fst
  have split : ∀ H : Law (Spin (Torus d L)) → ℝ, Measurable H → (∀ g, |H g| ≤ 1) →
      PP.splitTests (ambient d L) μ U V (fun e => H (PP.G p i B e)) W := by
    intro H hH bH h mh bh
    exact facts.2.2 i H (fun z => h (W z)) hH bH
      ⟨mh.comp hW.1, fun z w eq => congrArg h (hW.2 z w eq)⟩ (fun z => bh (W z))
  have trunc := clip _ _ (ambient d L) μ U V W hV hW.1 iU iW
    (split (fun _ => 1) measurable_const (fun _ => le_of_eq abs_one))
  exact lim _ _ (ambient d L) μ U V (fun e => F (PP.G p i B e)) W
    hU hV hW.1 (hF.comp hG) (fun e => bound _)
    (inc _ _ U V _ hU pos hV trunc) iW (split F hF bound)

end Parisi
