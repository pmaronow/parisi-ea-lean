module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private theorem form_small_mono {d : Dim} {L : Side} (F : Form d L) {n R n' R' : ℕ}
    (h : F.Small n R) (hn : n ≤ n') (hR : R ≤ R') : F.Small n' R' := by
  unfold Form.Small Form.Valid at h ⊢
  obtain ⟨hV, hm⟩ := h
  refine ⟨fun a ha => ?_, hm⟩
  obtain ⟨hu, hA, hc, hr⟩ := hV a ha
  unfold AtSites at hA ⊢
  refine ⟨hu, ?_, hc, fun x hx => le_trans (hr x hx) hR⟩
  intro σ τ hag
  exact hA σ τ fun i hi x hx => hag i (lt_of_lt_of_le hi hn) x hx

private theorem chainOK_mono {d : Dim} {L : Side} {J : Chain d L} {r : Torus d L}
    {n R n' R' : ℕ} (h : chainOK J r n R) (hn : n ≤ n') (hR : R ≤ R') :
    chainOK J r n' R' := by
  intro C hC
  obtain ⟨h1, h2⟩ := h C hC
  exact ⟨form_small_mono C h1 hn hR, h2⟩

private theorem chainOK_append_mult {d : Dim} {L : Side} {J : Chain d L}
    {r : Torus d L} {n R : ℕ} (hJ : chainOK J r n R) (M : Form d L)
    (hM : M.Small n R) (hE : IsEven r M.value) :
    chainOK (J ++ [Factor.mult M]) r n R := by
  intro C hC
  rcases List.mem_append.1 hC with h | h
  · exact hJ C h
  · simp at h
    subst h
    exact ⟨hM, hE⟩

private theorem chainOK_append_mult_conv {d : Dim} {L : Side} {J : Chain d L}
    {r : Torus d L} {n R : ℕ} (hJ : chainOK J r n R) (M : Form d L) (s : Torus d L)
    (hM : M.Small n R) (hE : IsEven r M.value) :
    chainOK (J ++ [Factor.mult M, Factor.conv s]) r n R := by
  intro C hC
  rcases List.mem_append.1 hC with h | h
  · exact hJ C h
  · simp at h
    subst h
    exact ⟨hM, hE⟩

private theorem chainWidth_append_mult {d : Dim} {L : Side} (J : Chain d L) (M : Form d L) :
    chainWidth (J ++ [Factor.mult M]) = chainWidth J + M.width := by
  simp [chainWidth, factorWidth, List.map_append, List.sum_append]

private theorem chainWidth_append_mult_conv {d : Dim} {L : Side} (J : Chain d L)
    (M : Form d L) (s : Torus d L) :
    chainWidth (J ++ [Factor.mult M, Factor.conv s]) = chainWidth J + M.width := by
  simp [chainWidth, factorWidth, List.map_append, List.sum_append]

private theorem len_append_mult {d : Dim} {L : Side} (J : Chain d L) (M : Form d L) :
    len (J ++ [Factor.mult M]) = len J := by
  simp [len, List.map_append, List.sum_append]

private theorem len_append_mult_conv {d : Dim} {L : Side} (J : Chain d L) (M : Form d L)
    (s : Torus d L) :
    len (J ++ [Factor.mult M, Factor.conv s]) = len J + 1 := by
  simp [len, List.map_append, List.sum_append]

private theorem ends_append_mult_conv {d : Dim} {L : Side} (J : Chain d L) (M : Form d L)
    (s : Torus d L) : ends (J ++ [Factor.mult M, Factor.conv s]) := by
  unfold ends
  rw [List.reverse_append]
  exact trivial

private theorem starts_append_of_pos {d : Dim} {L : Side} (J K : Chain d L)
    (h0 : 0 < len J) (hJ : starts J) : starts (J ++ K) := by
  cases J with
  | nil => exact absurd h0 (by simp [len])
  | cons x J' =>
    cases x with
    | conv t => exact trivial
    | mult C => exact False.elim hJ

public theorem TayGAppend : Parisi.TayGAppendStatement := by
  unfold Parisi.TayGAppendStatement
  intro d L N m n v R b s hO a w M f hS hM hf
  have hO' := hO
  unfold Parisi.Spatial.oriented at hO'
  obtain ⟨h4m, _, _, hs0, hb, hs3, hNOK, _, hlen, _, _⟩ := hO'
  obtain ⟨hNc, _, _, _⟩ := hNOK
  obtain ⟨hMS, hMw, hMe, _⟩ := hM
  obtain ⟨hfS, hfw, hfo, _⟩ := hf
  obtain ⟨haS1, haS2, haNe⟩ := hS a (by simp)
  have hNw : N.width = chainWidth N.chain + N.input.width := rfl
  have hChain : chainOK N.chain (b+b+s) (n+4*m) (8*R+4*m+3) :=
    chainOK_mono hNc (by omega) (by omega)
  have hMS' : M.Small (n+4*m) (8*R+4*m+3) := form_small_mono M hMS (by omega) (by omega)
  have hfS' : f.Small (n+4*m) (8*R+4*m+3) := form_small_mono f hfS (by omega) (by omega)
  have hbR : radius b ≤ 8*R+4*m+3 := by omega
  have hsR : radius s ≤ 8*R+4*m+3 := by omega

  have hDChain : chainOK (N.chain ++ [Factor.mult M, Factor.conv s]) (b+b+s)
      (n+4*m) (8*R+4*m+3) :=
    chainOK_append_mult_conv hChain M s hMS' hMe
  have hDWidth : chainWidth (N.chain ++ [Factor.mult M, Factor.conv s]) + f.width
      ≤ N.width + 6*m := by
    rw [chainWidth_append_mult_conv, hNw]
    omega
  have hDOK : Parisi.Spatial.Node.OK (Parisi.tayGChild N M f s) (b+b+s) (n+4*m)
      (N.width+6*m) (8*R+4*m+3) :=
    And.intro hDChain (And.intro hfS' (And.intro hfo hDWidth))
  have hDLen : len (N.chain ++ [Factor.mult M, Factor.conv s]) = len N.chain + 1 :=
    len_append_mult_conv _ _ _
  have hDEnds : ends (N.chain ++ [Factor.mult M, Factor.conv s]) :=
    ends_append_mult_conv _ _ _
  have hDStarts : 0 < len N.chain → starts N.chain →
      starts (N.chain ++ [Factor.mult M, Factor.conv s]) :=
    fun h0 h1 => starts_append_of_pos _ _ h0 h1
  have hChildOK : Parisi.tayGChildOK N (b+b+s) m n R (Parisi.tayGChild N M f s) :=
    And.intro hDOK (And.intro hDLen (And.intro hDEnds hDStarts))

  have hSChain : chainOK (N.chain ++ [Factor.mult M]) (b+b+s) (n+4*m) (8*R+4*m+3) :=
    chainOK_append_mult hChain M hMS' hMe
  have hSWidth : chainWidth (N.chain ++ [Factor.mult M]) ≤ N.width + 6*m := by
    rw [chainWidth_append_mult, hNw]
    omega
  have hSLen : len (N.chain ++ [Factor.mult M]) ≤ 4*m := by
    rw [len_append_mult]
    omega
  have hShift : Parisi.Spatial.Shift.OK (Parisi.tayGShift b s a) (b+b+s) (n+4*m)
      (8*R+4*m+3) :=
    And.intro hs0 (And.intro rfl (And.intro hbR (And.intro hsR
      (And.intro haS1 (And.intro haS2 haNe)))))
  have hEOK : Parisi.Spatial.Emission.OK (Parisi.tayGSignal N M b s a) (b+b+s) m
      (n+4*m) (N.width+6*m) (8*R+4*m+3) :=
    And.intro hSChain (And.intro hSWidth (And.intro hSLen hShift))
  have hSLenEq : len (N.chain ++ [Factor.mult M]) = len N.chain := len_append_mult _ _
  have hSigOK : Parisi.tayGSignalOK N (b+b+s) m n R (Parisi.tayGSignal N M b s a) :=
    And.intro hEOK (And.intro hSLenEq (And.intro hb hs3))
  exact And.intro hChildOK hSigOK

end Parisi.TaylorExpansion.Proofs
