module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

variable {d : Dim} {L : Side}

private theorem nil_chainOK_CRI (r : Torus d L) (n R : ℕ) :
    Spatial.chainOK ([] : Spatial.Chain d L) r n R := by
  simp [Spatial.chainOK]

private theorem single_chainOK_CRI (s r : Torus d L) (n R : ℕ) :
    Spatial.chainOK ([Spatial.Factor.conv s] : Spatial.Chain d L) r n R := by
  simp [Spatial.chainOK]

private theorem nil_chainWidth_CRI : Spatial.chainWidth ([] : Spatial.Chain d L) = 0 := by
  simp [Spatial.chainWidth]

private theorem single_chainWidth_CRI (s : Torus d L) :
    Spatial.chainWidth ([Spatial.Factor.conv s] : Spatial.Chain d L) = 0 := by
  simp [Spatial.chainWidth, Spatial.factorWidth]

private theorem nil_len_CRI : Spatial.len ([] : Spatial.Chain d L) = 0 := by
  simp [Spatial.len]

private theorem single_len_CRI (s : Torus d L) :
    Spatial.len ([Spatial.Factor.conv s] : Spatial.Chain d L) = 1 := by
  simp [Spatial.len]

private theorem shift_ok_CRI {B : Finset (Torus d L)} {R n a a' : ℕ} {b s : Torus d L}
    (hmove : Parisi.CRMove B R b s) (ha : a < n) (ha' : a' < n) (hne : a ≠ a') :
    (Parisi.crShift b s a a').OK (b+b+s) n (R+1) := by
  unfold Spatial.Shift.OK
  exact ⟨hmove.ne, rfl, Nat.le_succ_of_le hmove.rb, hmove.rs, ha, ha', hne⟩

private theorem emission_ok_CRI {B : Finset (Torus d L)} {R n a a' m v : ℕ} {b s : Torus d L}
    (hmove : Parisi.CRMove B R b s) (ha : a < n) (ha' : a' < n) (hne : a ≠ a') :
    (Spatial.Emission.mk ([] : Spatial.Chain d L) (Parisi.crShift b s a a')).OK
      (b+b+s) m n (v+1) (R+1) := by
  unfold Spatial.Emission.OK
  refine ⟨nil_chainOK_CRI _ _ _, ?_, ?_, shift_ok_CRI hmove ha ha' hne⟩
  · show Spatial.chainWidth ([] : Spatial.Chain d L) ≤ v+1
    rw [nil_chainWidth_CRI]
    omega
  · show Spatial.len ([] : Spatial.Chain d L) ≤ 4*m
    rw [nil_len_CRI]
    omega

private theorem node_width_CRI (s : Torus d L) (ψ : Spatial.Form d L) (hψw : ψ.width = 1) :
    (Parisi.crNode s ψ).width = 1 := by
  show Spatial.chainWidth ([Spatial.Factor.conv s] : Spatial.Chain d L) + ψ.width = 1
  rw [single_chainWidth_CRI, hψw]

private theorem node_ok_CRI {v R n : ℕ} (s r : Torus d L) (ψ : Spatial.Form d L)
    (hψ : ψ.Small n (R+1)) (hodd : Spatial.IsOdd r ψ.value) (hψw : ψ.width = 1) :
    (Parisi.crNode s ψ).OK r n (v+1) (R+1) := by
  unfold Spatial.Node.OK
  refine ⟨single_chainOK_CRI s r n (R+1), hψ, hodd, ?_⟩
  rw [node_width_CRI s ψ hψw]
  omega

public theorem CRInputs : Parisi.CRInputsStatement := by
  unfold Parisi.CRInputsStatement
  intro d L B b s A m n v R a a' F ψ hB hext hmove ha ha' hne hF hFw hψ hψw hodd
  have h4m : 4 ≤ m := hext.1.2.1
  refine ⟨emission_ok_CRI hmove ha ha' hne, ?_, ?_⟩
  · show F.width + Spatial.chainWidth ([] : Spatial.Chain d L) ≤ v+1
    rw [nil_chainWidth_CRI]
    omega
  · unfold Spatial.pinInput
    have hw : (Parisi.crNode s ψ).width = 1 := node_width_CRI s ψ hψw
    have hl : Spatial.len (Parisi.crNode s ψ).chain = 1 := single_len_CRI s
    refine ⟨hB, hext, hmove.rr, hF, node_ok_CRI s (b+b+s) ψ hψ hodd hψw, ?_, ?_, ?_⟩
    · rw [hw]
      omega
    · rw [hl]
      omega
    · rw [hl]
      omega

end Parisi.ComparisonRecursion.Proofs
