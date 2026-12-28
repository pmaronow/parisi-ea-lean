module
public import Parisi.ColumnSwap.Statements.Laws

public section
namespace Parisi
open Spatial ColumnSwap MeasureTheory

theorem csLaws_of_integrals (massOne : csAmbientStatement) (restriction : csRestrictedStatement)
    (inner : csInnerStatement) (wt : csWeightStatement) (integrate : csIntegrateStatement) :
    csLawsStatement := by
  intro p d L ha i n B
  have hprob : IsProbabilityMeasure (ambient d L) := massOne ha
  have hK : Measurable (kernelAt p i B) :=
    (ha.2.2.2.2.2.1 (torusK d L) (amp d L i ∅) B).1
  have h := wt hprob (kernelAt p i B) hK (n := n)
  have he : ∀ f : Test d L, First n f →
      expect p i B f = ∑ a : Slots d L n, table p i B a * f (pad a) :=
    fun f hf => (integrate p i B n (fun a => (h a).2.2) f
      (fun ω => inner restriction (kernelAt p i B ω) n f hf)).2
  refine ⟨fun a => integral_nonneg (h a).1, ?_, he⟩
  have h1 := he (fun _ => 1) (fun _ _ _ => rfl)
  simpa [expect, markedAverage] using h1.symm

theorem csFirstNode_of_matrix (form : csFormBoundStatement) (mat : csFirstMatrixStatement) :
    csFirstNodeStatement := by
  intro d L N r n v R hN x σ τ h
  have eq : N.input.value σ = N.input.value τ :=
    funext fun z => (form n R N.input hN.2.1.1).2.2 z σ τ h
  change act (matrix N.chain σ) (N.input.value σ) x = act (matrix N.chain τ) (N.input.value τ) x
  rw [mat form _ _ _ _ hN.1 σ τ h, eq]

theorem csFirstInteraction_of_matrix (form : csFormBoundStatement) (mat : csFirstMatrixStatement) :
    csFirstInteractionStatement := by
  intro d L N r n v R hN F hF x y σ τ h
  unfold interaction
  have hf : F σ x = F τ x := hF x σ τ h
  have hi : N.input.value σ y = N.input.value τ y := (form n R N.input hN.2.1.1).2.2 y σ τ h
  rw [hf, mat form _ _ _ _ hN.1 σ τ h, hi]

theorem csForm_covariant {d : Dim} {L : Side} (U : Form d L) : covariant U.value := by
  intro σ x
  have h : move (move σ x) 0 = move σ x := by
    funext a z
    simp [move]
  simp only [Form.value, h]

theorem csPinnedNode_of_translation (form : csFormBoundStatement) (first : csFirstNodeStatement)
    (conv : csTranslateConvStatement) (mat : csTranslateMatrixStatement)
    (node : csTranslateNodeStatement) (origin : csAtOriginStatement) :
    csPinnedNodeStatement := by
  intro p d L hd hs ha i B F N r n v R S hF hN
  refine origin hd ha i B n (fun σ x => F.value σ x * result N σ x) ?_ ?_
  · intro x σ τ h
    exact congrArg₂ (· * ·) ((form n S F hF).2.2 x σ τ h) (first N r n v R hN x σ τ h)
  · intro σ x
    exact congrArg₂ (· * ·) (csForm_covariant F σ x) (node conv mat hd hs N σ x)

end Parisi
