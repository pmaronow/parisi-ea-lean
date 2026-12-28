module
public import Parisi.GuerraFinite.Statements.Exchange

public section
open MeasureTheory
namespace Parisi
open Cascade

theorem gfJointAverage_of_forest (meas : GFMeasJointStatement) (int : GFJointIntStatement)
    (forest : GFForestStatement) : GFJointAverageStatement := by
  intro pw V Ω _ _ _ r h m hm μ _ H ctrl
  have mj := (meas V Ω r h H ctrl.1).2
  have hi := int V Ω r h m μ H ctrl mj
  exact ⟨hi, forest V Ω r h m μ H (pw r m hm).1 mj hi⟩

theorem gfExchange_of_joint (avg : GFJointAverageStatement) (perm : GFReorderStatement) :
    GFExchangeStatement := by
  intro pw V Ω _ _ _ r h m hm μ _ H ctrl
  obtain ⟨hi, _, he⟩ := avg pw V _ r h m hm _ H ctrl
  exact he.trans (perm _ _ _ (weightLaw m).toMeasure μ (gfNoise V r) (gfJoint h H) hi)

theorem gfIntegratedComparison_of_cuts (cuts : GFCutComparisonStatement)
    (avg : GFJointAverageStatement) : GFIntegratedComparisonStatement := by
  intro wi nr pw V Ω T _ _ _ _ r h m hm μ ρ _ _ A B C E D ia ib la lb ca cb ord diag
  have ha := (avg pw V Ω r h m hm μ A ca).2.1
  have hb := (avg pw V T r h m hm ρ B cb).2.1
  have hc := cuts wi nr (GFState V r) Ω T μ ρ A B C E D ia ib la lb ord diag
  have he := integral_mono ha (hb.add (integrable_const (D/2)))
    (fun e => hc (gfRef h (weights m e)))
  simp only [Pi.add_apply] at he
  rw [integral_add hb (integrable_const (D/2)), integral_const, probReal_univ, one_smul] at he
  exact he

end Parisi
