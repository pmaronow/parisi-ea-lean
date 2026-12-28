module
public import Parisi.OddIteration.Statements.Ends

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

private theorem oi_atSites_mono {d : Dim} {L : Side} {n n' : ℕ} {Z : Finset (Torus d L)}
    {F : Test d L} (h : AtSites n Z F) (hn : n ≤ n') : AtSites n' Z F := by
  unfold AtSites at h ⊢
  exact fun σ τ hst => h σ τ (fun i hi x hx => hst i (Nat.lt_of_lt_of_le hi hn) x hx)

private theorem oi_small_mono {d : Dim} {L : Side} {F : Form d L} {n n' R R' : ℕ}
    (h : F.Small n R) (hn : n ≤ n') (hR : R ≤ R') : F.Small n' R' := by
  unfold Form.Small Form.Valid at h ⊢
  refine ⟨fun a ha => ?_, h.2⟩
  obtain ⟨hu, hA, hc, hr⟩ := h.1 a ha
  exact ⟨hu, oi_atSites_mono hA hn, hc, fun x hx => Nat.le_trans (hr x hx) hR⟩

private theorem oi_chainOK_append {d : Dim} {L : Side} {P c : Chain d L} {r : Torus d L}
    {n n' R R' : ℕ} (hP : chainOK P r n R) (hc : chainOK c r n' R')
    (hn : n ≤ n') (hR : R ≤ R') : chainOK (P ++ c) r n' R' := by
  unfold chainOK at hP hc ⊢
  intro C hC
  rcases List.mem_append.mp hC with h | h
  · obtain ⟨hS, hE⟩ := hP C h
    exact ⟨oi_small_mono hS hn hR, hE⟩
  · exact hc C h

private theorem oi_len_append {d : Dim} {L : Side} (J K : Chain d L) :
    len (J ++ K) = len J + len K := by
  unfold len
  rw [List.map_append, List.sum_append]

private theorem oi_chainWidth_append {d : Dim} {L : Side} (J K : Chain d L) :
    chainWidth (J ++ K) = chainWidth J + chainWidth K := by
  unfold chainWidth
  rw [List.map_append, List.sum_append]

public theorem OiERestoreOK : Parisi.oiERestoreOKStatement := by
  unfold Parisi.oiERestoreOKStatement
  intro d L F G P E r m n R n' v' R' hn hR hlenP hchainP hG hE a ha
  have ha' : a ∈ E.signals.map (fun b => (b.1, (⟨P ++ b.2.chain, b.2.shift⟩ : Emission d L))) := ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨hlen, hOK, hw⟩ := hE b hb
  unfold Emission.OK at hOK
  obtain ⟨hc, hwc, hlc, hsh⟩ := hOK
  refine ⟨?_, ?_, ?_⟩
  · show 0 < len (P ++ b.2.chain)
    rw [oi_len_append, hlenP]
    omega
  · show Emission.OK (⟨P ++ b.2.chain, b.2.shift⟩ : Emission d L) r m n' v' R'
    unfold Emission.OK
    refine ⟨oi_chainOK_append hchainP hc hn hR, ?_, ?_, hsh⟩
    · show chainWidth (P ++ b.2.chain) ≤ v'
      rw [oi_chainWidth_append]
      omega
    · show len (P ++ b.2.chain) ≤ 4 * m
      rw [oi_len_append, hlenP]
      omega
  · show F.width + chainWidth (P ++ b.2.chain) ≤ v'
    rw [oi_chainWidth_append]
    omega

end Parisi.OddIteration.Proofs
