module
public import Parisi.OddIteration.Statements.Tree

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private theorem oiSubtree_by_rank
    (hRank : oiRankStatement) (hFold : oiFoldStatement) (hJoin : oiJoinStatement)
    (d : Dim) (L : Side) (m k : ℕ) (H : ℝ) (P : OiCert)
    (Z : Node d L → OiPair) (I : ℕ → Node d L → Prop)
    (hm : 4 ≤ m) (hk : k ≤ 4*m) (hH : 1 ≤ H) (hS : oiStable P)
    (hR : oiRules m k H P Z I) :
    ∀ r : ℕ, ∀ (t h : ℕ) (N : Node d L),
      oiRank m h (len N.chain) = r → oiState m k t h (len N.chain) → I t N →
      P ((2*H)^(10*m^2-t)) (oiValue Z h N) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro t h N hr hst hI
    have h2H : (1:ℝ) ≤ 2*H := by linarith
    have hT1 : (1:ℝ) ≤ (2*H)^(10*m^2-t) := one_le_pow₀ h2H
    by_cases hstop : h = 2*m ∨ len N.chain = 4*m
    · exact hS.2.1 1 ((2*H)^(10*m^2-t)) (oiValue Z h N) zero_le_one hT1
        ((hR t h N hst hI).1 hstop)
    · have hh : h ≤ 2*m := hst.1
      have hj : len N.chain ≤ 4*m := hst.2.1
      have hh' : h < 2*m := lt_of_le_of_ne hh (fun e => hstop (Or.inl e))
      have hj' : len N.chain < 4*m := lt_of_le_of_ne hj (fun e => hstop (Or.inr e))
      have hRk := (hRank m k hm hk).2 t h (len N.chain) hst hh' hj'
      have htT : t < 10*m^2 := hRk.1
      obtain ⟨l, hcharged, hkids, hres⟩ := (hR t h N hst hI).2 hh' hj' htT
      have hu : (0:ℝ) ≤ (2*H)^(10*m^2-(t+1)) := pow_nonneg (by linarith) _
      have hkid : ∀ a ∈ l, (len a.2.chain = len N.chain + 1 ∨ len a.2.chain < len N.chain) ∧
          P ((2*H)^(10*m^2-(t+1))) (oiValue Z (oiInc h (len N.chain) (len a.2.chain)) a.2) := by
        intro a ha
        obtain ⟨hla, hIa⟩ := hkids a ha
        obtain ⟨hlt, hstA⟩ := hRk.2 (len a.2.chain) hla
        exact ⟨hla, ih _ (hlt.trans_eq hr) (t+1) (oiInc h (len N.chain) (len a.2.chain)) a.2
          rfl hstA hIa⟩
      obtain ⟨hcn, hsum⟩ := hFold d L P Z h (len N.chain) l ((2*H)^(10*m^2-(t+1)))
        hS hu hkid
      have hexp : 10*m^2 - (t+1) + 1 = 10*m^2 - t := by omega
      have hjoin := hJoin P (oiValue Z h N) (oiSum Z h l) H (oiCharged (len N.chain) l)
        (10*m^2-(t+1)) hS hH hcn hcharged hres hsum
      rw [hexp] at hjoin
      exact hjoin

public theorem OiTreeInduction : Parisi.oiTreeInductionStatement := by
  unfold Parisi.oiTreeInductionStatement
  intro hRank hFold hJoin
  unfold Parisi.oiSubtreeStatement
  intro d L m k H P Z I hm hk hH hS hR t h N hst hI
  exact oiSubtree_by_rank hRank hFold hJoin d L m k H P Z I hm hk hH hS hR _ t h N rfl hst hI

end Parisi.OddIteration.Proofs
