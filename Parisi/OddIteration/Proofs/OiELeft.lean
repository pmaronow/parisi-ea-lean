module
public import Parisi.OddIteration.Statements.Ends

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private theorem len_nil' {d : Dim} {L : Side} : len ([] : Chain d L) = 0 := by
  simp [len]

private theorem len_append' {d : Dim} {L : Side} (P M : Chain d L) :
    len (P ++ M) = len P + len M := by
  simp [len]

private theorem len_cons_mult' {d : Dim} {L : Side} (C : Form d L) (P : Chain d L) :
    len (Factor.mult C :: P) = len P := by
  simp [len]

private theorem chainWidth_append' {d : Dim} {L : Side} (P M : Chain d L) :
    chainWidth (P ++ M) = chainWidth P + chainWidth M := by
  simp [chainWidth]

private theorem chainWidth_cons_mult' {d : Dim} {L : Side} (C : Form d L) (P : Chain d L) :
    chainWidth (Factor.mult C :: P) = C.width + chainWidth P := by
  simp [chainWidth, factorWidth]

private theorem chainOK_nil' {d : Dim} {L : Side} (r : Torus d L) (n R : ℕ) :
    chainOK ([] : Chain d L) r n R := by
  unfold chainOK
  intro C h
  simp at h

private theorem starts_append_of_ne' {d : Dim} {L : Side}
    (l k : Chain d L) (h : l ≠ []) :
    starts (l ++ k) ↔ starts l := by
  cases l with
  | nil => exact absurd rfl h
  | cons f t =>
    cases f <;> simp [starts]

private theorem strip_aux' (hP : Parisi.oiEProductStatement)
    (hD : Parisi.oiEDiagonalStatement) {d : Dim} {L : Side} (r : Torus d L) (n R : ℕ) :
    ∀ (J : Chain d L) (F : Form d L), F.Small n R → chainOK J r n R →
      ∃ (G : Form d L) (P M : Chain d L), J = P ++ M ∧ starts M ∧ len P = 0 ∧
        chainOK P r n R ∧ G.Small n R ∧ G.width = F.width + chainWidth P ∧
        Parisi.oiECarry F G P := by
  intro J
  induction J with
  | nil =>
    intro F hF _
    refine ⟨F, [], [], rfl, ?_, len_nil', chainOK_nil' r n R, hF, ?_, ?_⟩
    · simp [starts]
    · simp [chainWidth]
    · unfold Parisi.oiECarry
      intro K ψ σ x
      rfl
  | cons f J ih =>
    intro F hF hOK
    cases f with
    | conv s =>
      refine ⟨F, [], Factor.conv s :: J, rfl, ?_, len_nil', chainOK_nil' r n R, hF, ?_, ?_⟩
      · simp [starts]
      · simp [chainWidth]
      · unfold Parisi.oiECarry
        intro K ψ σ x
        rfl
    | mult C =>
      have hC := hOK C (by simp)
      have hJOK : chainOK J r n R := fun C' h => hOK C' (List.mem_cons_of_mem _ h)
      obtain ⟨F', hF'S, hF'W, hF'V⟩ := hP d L F C n R hF hC.1
      obtain ⟨G, P, M, hJe, hMs, hPl, hPOK, hGS, hGW, hGC⟩ := ih F' hF'S hJOK
      refine ⟨G, Factor.mult C :: P, M, ?_, hMs, ?_, ?_, hGS, ?_, ?_⟩
      · rw [hJe, List.cons_append]
      · rw [len_cons_mult', hPl]
      · intro C' hC'
        rcases List.mem_cons.1 hC' with h | h
        · cases h
          exact hC
        · exact hPOK C' h
      · rw [chainWidth_cons_mult', hGW, hF'W]
        omega
      · unfold Parisi.oiECarry
        intro K ψ σ x
        have h1 : applyChain (Factor.mult C :: (P ++ K)) ψ σ x
            = C.value σ x * applyChain (P ++ K) ψ σ x := by
          rw [(hD d L (P ++ K) C ψ).2]
        calc F.value σ x * applyChain (Factor.mult C :: P ++ K) ψ σ x
            = (F.value σ x * C.value σ x) * applyChain (P ++ K) ψ σ x := by
              rw [List.cons_append, h1]
              ring
          _ = F'.value σ x * applyChain (P ++ K) ψ σ x := by
              rw [hF'V σ x]
          _ = G.value σ x * applyChain K ψ σ x := hGC K ψ σ x

public theorem OiELeft : Parisi.oiELeftStatement := by
  unfold Parisi.oiELeftStatement
  intro hP hD d L B N F r A m n v R hin hends
  obtain ⟨hB, hext, hr, hF, hN, hwid, hpos, hle⟩ := hin
  obtain ⟨hNOK, hIS, hIO, hNW⟩ := hN
  obtain ⟨G, P, M, hJ, hMs, hPl, hPOK, hGS, hGW, hGC⟩ :=
    strip_aux' hP hD r n R N.chain F hF hNOK
  have hlen : len N.chain = len M := by
    rw [hJ, len_append', hPl, Nat.zero_add]
  have hMne : M ≠ [] := by
    intro hM
    rw [hM, len_nil'] at hlen
    omega
  have hEM : ends M := by
    have hE : starts N.chain.reverse := hends
    rw [hJ, List.reverse_append] at hE
    have hMr : M.reverse ≠ [] := by
      intro h
      exact hMne (List.reverse_eq_nil_iff.mp h)
    exact (starts_append_of_ne' M.reverse P.reverse hMr).1 hE
  have hcw : chainWidth N.chain = chainWidth P + chainWidth M := by
    rw [hJ, chainWidth_append']
  have hwid' : F.width + (chainWidth N.chain + N.input.width) ≤ v := hwid
  have hNW' : chainWidth N.chain + N.input.width ≤ v := hNW
  have hMchain : chainOK M r n R := by
    intro C' h
    apply hNOK C'
    rw [hJ]
    exact List.mem_append_right P h
  have hWidthM : G.width + (chainWidth M + N.input.width) ≤ v := by
    omega
  have hMWidth : chainWidth M + N.input.width ≤ v := by
    omega
  have hpos' : 0 < len M := by omega
  have hle' : len M ≤ 4 * m := by omega
  refine ⟨{ chain := M, input := N.input }, G, P, ?_, hMs, hEM, hPl, hPOK, hGW, hJ, rfl, hGC⟩
  unfold Parisi.Spatial.pinInput
  refine ⟨hB, hext, hr, hGS, ?_, hWidthM, hpos', hle'⟩
  unfold Parisi.Spatial.Node.OK
  exact ⟨hMchain, hIS, hIO, hMWidth⟩

end Parisi.OddIteration.Proofs
