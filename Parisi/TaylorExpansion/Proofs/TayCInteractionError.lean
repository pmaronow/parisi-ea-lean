module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs
open Parisi.Spatial

private theorem abs_form_value_le_one {d : Dim} {L : Side} (hF : tayForms d L)
    {n v R : ℕ} (G : Form d L) (hV : G.Valid n R) (hw : G.width ≤ v) (hm : G.mass ≤ 1)
    (σ : Config d L) (x : Torus d L) : |G.value σ x| ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hb⟩ := hF
  have hrep : tayRep n v R 1 G.value := by
    unfold tayRep
    exact ⟨G, hV, hw, hm, rfl⟩
  exact hb n v R 1 G.value hrep σ x

private theorem tayCInteraction_sub_eq {d : Dim} {L : Side} (N : Node d L) (F : Form d L)
    (h : Torus d L) (σ : Config d L) (x : Torus d L) :
    tayCInteraction N F h false σ x - tayCInteraction N F h true σ x =
      (F.value σ x * N.input.value σ (x+h)) *
        (matrix N.chain σ false x (x+h) - matrix N.chain σ true x (x+h)) := by
  unfold tayCInteraction
  ring

public theorem TayCInteractionError : Parisi.TayCInteractionErrorStatement := by
  unfold Parisi.TayCInteractionErrorStatement
  intro d L hcf hF N A m n v R b s B F hP h σ x
  obtain ⟨hOr, -, -, hFS, hFW, hlen, -⟩ := hP
  obtain ⟨-, -, -, -, -, -, hNOK, -, -, -, -⟩ := hOr
  obtain ⟨hch, hIS, -, hNW⟩ := hNOK
  obtain ⟨hFV, hFM⟩ := hFS
  obtain ⟨hIV, hIM⟩ := hIS
  have hFv : F.width ≤ v := by omega
  have hIv : N.input.width ≤ v := by
    have h1 : N.width = chainWidth N.chain + N.input.width := rfl
    omega
  have hF1 : |F.value σ x| ≤ 1 := abs_form_value_le_one hF F hFV hFv hFM σ x
  have hI1 : |N.input.value σ (x+h)| ≤ 1 :=
    abs_form_value_le_one hF N.input hIV hIv hIM σ (x+h)
  obtain ⟨-, -, hZ⟩ := hcf.2 N.chain (b+b+s) n (2*R) hch
  have hM : |matrix N.chain σ false x (x+h) - matrix N.chain σ true x (x+h)| ≤
      2^(len N.chain) * Real.sqrt (rho d L) :=
    ((hZ hlen).1 σ x (x+h)).1
  have hFI : |F.value σ x| * |N.input.value σ (x+h)| ≤ 1 :=
    (mul_le_mul hF1 hI1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [tayCInteraction_sub_eq, abs_mul, abs_mul]
  exact (mul_le_mul hFI hM (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Parisi.TaylorExpansion.Proofs
