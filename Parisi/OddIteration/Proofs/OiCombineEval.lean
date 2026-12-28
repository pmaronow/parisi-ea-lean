module
public import Parisi.OddIteration.Statements.Collect

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

private theorem evalList_nil_zero {X : Type} (f : X → ℝ) :
    evalList ([] : List (ℝ × X)) f = 0 := by
  simp [evalList]

public theorem OiCombineEval : Parisi.oiCombineEvalStatement := by
  unfold Parisi.oiCombineEvalStatement
  intro hFF hLin hCV p d L hAux i B F n R s E G hEc hGc hEV hGV
  have hV := hCV d L s E G
  have hEF : First n (fun σ => E.correction.value σ 0) := hFF d L E.correction n R hEV 0
  have hGF : First n (fun σ => G.correction.value σ 0) := hFF d L G.correction n R hGV 0
  have hlin : expect p i B (fun σ => s * E.correction.value σ 0 + G.correction.value σ 0) =
      s * expect p i B (fun σ => E.correction.value σ 0) +
        expect p i B (fun σ => G.correction.value σ 0) :=
    hLin p d L hAux i B n _ _ s hEF hGF
  have hcorr : expect p i B (fun σ => (Parisi.oiCombine s E G).correction.value σ 0) =
      s * expect p i B (fun σ => E.correction.value σ 0) +
        expect p i B (fun σ => G.correction.value σ 0) := by
    rw [← hlin]
    exact congrArg (expect p i B) (funext fun σ => hV.1 σ 0)
  have hChild : (Parisi.oiCombine s E G).children = [] := rfl
  unfold Expansion.pinnedAt
  rw [hChild, hEc, hGc, hV.2, hcorr]
  simp only [evalList_nil_zero]
  ring

end Parisi.OddIteration.Proofs
