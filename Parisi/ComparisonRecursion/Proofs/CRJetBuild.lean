module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Spatial Contracts

private theorem crRep_transport {d : Dim} {L : Side} {n v R n' v' R' : ℕ} {a a' : ℝ}
    {F G : Test d L} (hn : n = n') (hv : v = v') (hR : R = R') (ha : a = a')
    (hF : ∀ σ, F σ = G σ) (h : crRep n v R a F) :
    crRep n' v' R' a' G := by
  subst hn hv hR ha
  have hFG : F = G := funext hF
  subst hFG
  exact h

private theorem move_zero_eq {d : Dim} {L : Side} (σ : Config d L) :
    move σ 0 = σ := by
  funext i z
  simp [move]

private theorem crRep_of_admissible {d : Dim} {L : Side} {n v R : ℕ} {F : Test d L}
    (h : AdmissibleTest n v R F) : crRep n v (R+1) 1 F := by
  unfold AdmissibleTest at h
  obtain ⟨hU, Z, hZc, hZr, hZs⟩ := h
  unfold crRep
  refine ⟨{ width := v, atoms := [{ scalar := 1, offsets := Z, test := F }] }, ?_, ?_, ?_, ?_⟩
  · unfold Form.Valid
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨hU, hZs, hZc, fun x hx => Nat.le_trans (hZr x hx) (Nat.le_succ R)⟩
  · exact le_rfl
  · norm_num [Form.mass]
  · intro σ
    simp [Form.value, move_zero_eq]

private theorem crJet_rep (hmul : CRRepMulStatement) (hpad : CRRepPadStatement)
    (hscore : CRScoreRepStatement) (p : Parameters) (d : Dim) (L : Side)
    (geo : GeometryStatement) (n v R m : ℕ) (B : Finset (Torus d L)) (b s : Torus d L)
    (F : Test d L) (hmove : CRMove B R b s) (hadm : AdmissibleTest n v R F) :
    ∀ j ≤ 2*m, crRep (n+2*j) (v+2*j) (R+1) (crM p n m ^ j) (crJet p n b s F j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact crRep_transport (by omega) (by omega) rfl (pow_zero _).symm
      (fun σ => rfl) (crRep_of_admissible hadm)
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hk : n + 2*j ≤ n + 4*m := by omega
    have hsc := hscore p d L geo n m (n+2*j) R B b s hmove hk
    have hpd := hpad d L (crJet p n b s F j) (n+2*j) (v+2*j) (R+1) (n+2*j+2) (v+2*j) (R+1)
      (crM p n m ^ j) (crM p n m ^ j) ih' (by omega) le_rfl le_rfl le_rfl
    have hm := hmul d L (n+2*j+2) (v+2*j) 2 (R+1) (crJet p n b s F j)
      (fun σ => p.t * score (n+2*j) b s σ) (crM p n m ^ j) (crM p n m) hpd hsc
    exact crRep_transport (by omega) (by omega) rfl (pow_succ _ _).symm
      (fun σ => by simp only [crJet]; ring) hm

public theorem CRJetBuild : Parisi.CRJetBuildStatement := by
  unfold Parisi.CRJetBuildStatement
  intro hmul hpad hscore
  unfold Parisi.CRJetRepStatement
  intro p d L geo n v R m B b s F hmove hadm
  exact crJet_rep hmul hpad hscore p d L geo n v R m B b s F hmove hadm

end Parisi.ComparisonRecursion.Proofs
