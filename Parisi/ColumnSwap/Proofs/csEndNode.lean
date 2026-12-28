module
public import Parisi.ColumnSwap.Statements.Shorten

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial

private theorem len_snoc_mult {d : Dim} {L : Side} (Q : Chain d L) (C : Form d L) :
    len (Q ++ [Factor.mult C]) = len Q := by
  simp [len]

private theorem chainWidth_snoc_mult {d : Dim} {L : Side} (Q : Chain d L) (C : Form d L) :
    chainWidth (Q ++ [Factor.mult C]) = chainWidth Q + C.width := by
  simp [chainWidth, factorWidth]

private theorem starts_of_snoc_mult {d : Dim} {L : Side} (Q : Chain d L) (C : Form d L)
    (h : starts (Q ++ [Factor.mult C])) : starts Q := by
  cases Q with
  | nil => simp [starts] at h
  | cons g Q' =>
    cases g with
    | conv s => simp [starts]
    | mult D => simp [starts] at h

private theorem endNode_aux
    (hAbs : Parisi.csAbsorbStatement) (hEnd : Parisi.csEndActionStatement)
    {d : Dim} {L : Side} (r : Torus d L) (n R : ℕ) (P : Chain d L) :
    chainOK P r n R → ∀ V : Form d L, V.Small n R → IsOdd r V.value →
      ∃ T : Node d L, T.OK r n (chainWidth P + V.width) R ∧ ends T.chain ∧
        len T.chain = len P ∧ (0 < len P → starts P → starts T.chain) ∧
        ∀ σ, Parisi.ColumnSwap.result T σ = applyChain P V.value σ := by
  induction P using List.reverseRecOn with
  | nil =>
    intro _ V hV hO
    refine ⟨{ chain := [], input := V }, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, hV, hO, le_rfl⟩
      intro C hC
      simp at hC
    · simp [ends, starts]
    · rfl
    · intro h _
      simp [len] at h
    · intro σ
      rfl
  | append_singleton Q f ih =>
    cases f with
    | conv s =>
      intro hP V hV hO
      refine ⟨{ chain := Q ++ [Factor.conv s], input := V }, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨hP, hV, hO, le_rfl⟩
      · simp [ends, starts]
      · rfl
      · intro _ h
        exact h
      · intro σ
        rfl
    | mult C =>
      intro hP V hV hO
      have hC : C.Small n R ∧ IsEven r C.value := hP C (by simp)
      have hQ : chainOK Q r n R := by
        intro C' hC'
        exact hP C' (by simp [hC'])
      obtain ⟨U, hUS, hUw, hUO, hUval⟩ := hAbs r n R C V hC.1 hC.2 hV hO
      obtain ⟨T, hTOK, hTends, hTlen, hTstarts, hTres⟩ := ih hQ U hUS hUO
      refine ⟨T, ?_, hTends, ?_, ?_, ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hTOK
        refine ⟨h1, h2, h3, le_trans h4 ?_⟩
        rw [chainWidth_snoc_mult]
        omega
      · rw [len_snoc_mult]
        exact hTlen
      · intro hlen hst
        rw [len_snoc_mult] at hlen
        exact hTstarts hlen (starts_of_snoc_mult Q C hst)
      · intro σ
        exact (hTres σ).trans (hEnd Q C V U hUval σ).symm

public theorem csEndNode : Parisi.csEndNodeStatement := by
  intro hAbs hEnd d L r n R P V hP hV hO
  exact endNode_aux hAbs hEnd r n R P hP V hV hO

end Parisi.ColumnSwap.Proofs
