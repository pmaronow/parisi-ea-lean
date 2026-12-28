module
public import Parisi.OddIteration.Statements.Terminal

public section
namespace Parisi
open Spatial

theorem oiTerminal_of_leaves (h : oiTerminalLeavesStatement) :
    oiFormFirstStatement ∧ oiExpectLinStatement ∧ oiTerminalStatement := by
  obtain ⟨hPrefix, hReplica, hInt, hExpect, hSq, hQuad, hCS, hForm, hFirst, hEnergy,
    hShift, hInvariant, hPin⟩ := h
  obtain ⟨hLin, hDom, hConst⟩ := hExpect (hInt hPrefix hReplica)
  obtain ⟨hFormFirst, hUnit⟩ := hForm
  refine ⟨hFormFirst, hLin, ?_⟩
  intro p d L hAux hChain N r n v R hN
  let Z := applyChain N.chain N.input.value
  let M := (2 * eta d)^(len N.chain)
  have hZ : FieldFirst n Z :=
    hFirst hFormFirst d L N.chain r n R N.input.value hN.1
      (hFormFirst d L N.input n R hN.2.1.1)
  have hOp : ∀ σ, OpBound (matrix N.chain σ) M :=
    fun σ => ((hChain.2 N.chain r n R hN.1).2.1 σ).1
  obtain ⟨hM, hBound⟩ := hEnergy d L N.chain N.input.value M hOp
    (hUnit d L N.input n R hN.2.1)
  have hPair := fun i : System =>
    hCS (hQuad hLin hDom) hConst p d L hAux i n Z M hZ hM
      (hSq hLin hDom hConst p d L hAux i n Z M hZ hBound)
  refine ⟨fun i => (hPair i).1, ?_⟩
  intro i B F C D A m hF hSum
  have hAtZero : expect p i ∅ (fun σ => |Z σ 0|) ≤ M :=
    (hInvariant p d L hAux i n Z hZ
      (hShift d L hChain N.chain r n R N.input hN.1)).trans_le (hPair i).2
  exact hPin hDom p d L hAux i B C D A m n (fun σ => F.value σ 0) (fun σ => Z σ 0) M
    hSum (hFormFirst d L F n R hF.1 0) (hZ 0) (fun σ => hUnit d L F n R hF σ 0) hAtZero

end Parisi
