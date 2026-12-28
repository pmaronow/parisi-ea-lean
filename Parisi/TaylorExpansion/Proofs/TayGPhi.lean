module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

noncomputable section

variable {d : Dim} {L : Side}

private def tayGAtom (a : ℕ × ℕ) (c : ℝ) (o : Torus d L) : Atom d L :=
  ⟨c, {o}, fun σ => Parisi.u σ a.1 a.2 o⟩

private def tayGBase (a : ℕ × ℕ) (s : Torus d L) : Form d L :=
  ⟨1, [tayGAtom a 1 0, tayGAtom a (-1) s]⟩

private lemma tayRadius_zero : radius (0 : Torus d L) = 0 := by
  simp [radius, torusDist]

private lemma tayAbs_sign_le (b : Bool) : |Parisi.sign b| ≤ 1 := by
  cases b <;> simp [Parisi.sign]

private lemma tayU_unit (a : ℕ × ℕ) (o : Torus d L) :
    UnitTest (fun σ : Spatial.Config d L => Parisi.u σ a.1 a.2 o) := by
  unfold UnitTest
  intro σ
  show |Parisi.u σ a.1 a.2 o| ≤ 1
  unfold Parisi.u
  rw [abs_mul]
  nlinarith [tayAbs_sign_le (σ a.1 o), tayAbs_sign_le (σ a.2 o),
    abs_nonneg (Parisi.sign (σ a.1 o)), abs_nonneg (Parisi.sign (σ a.2 o))]

private lemma tayU_move (a1 a2 : ℕ) (σ : Spatial.Config d L) (x z : Torus d L) :
    Parisi.u (Spatial.move σ x) a1 a2 z = Parisi.u σ a1 a2 (x + z) := rfl

private lemma tayU_flip (a1 a2 : ℕ) (σ : Spatial.Config d L) (c z : Torus d L) :
    Parisi.u (Spatial.flipped σ c) a1 a2 z = Parisi.u σ a1 a2 (c - z) := rfl

private lemma tayGAtom_ok (a : ℕ × ℕ) (c : ℝ) (o : Torus d L) (n R : ℕ)
    (ha1 : a.1 < n) (ha2 : a.2 < n) (ho : radius o ≤ R) :
    UnitTest (tayGAtom a c o).test ∧ AtSites n (tayGAtom a c o).offsets (tayGAtom a c o).test ∧
      (tayGAtom a c o).offsets.card ≤ 1 ∧ ∀ x ∈ (tayGAtom a c o).offsets, radius x ≤ R := by
  refine ⟨tayU_unit a o, ?_, ?_, ?_⟩
  · unfold AtSites
    intro σ τ hστ
    have h1 : σ a.1 o = τ a.1 o := hστ a.1 ha1 o (by simp [tayGAtom])
    have h2 : σ a.2 o = τ a.2 o := hστ a.2 ha2 o (by simp [tayGAtom])
    simp only [tayGAtom, Parisi.u, h1, h2]
  · simp [tayGAtom]
  · intro x hx
    have hx' : x = o := by simpa [tayGAtom] using hx
    rw [hx']
    exact ho

private lemma tayGBase_valid (a : ℕ × ℕ) (s : Torus d L) (n : ℕ)
    (ha1 : a.1 < n) (ha2 : a.2 < n) :
    (tayGBase a s).Valid n (radius s) := by
  unfold Form.Valid
  intro A hA
  simp only [tayGBase, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl
  · exact tayGAtom_ok a 1 0 n (radius s) ha1 ha2 (by rw [tayRadius_zero]; exact Nat.zero_le _)
  · exact tayGAtom_ok a (-1) s n (radius s) ha1 ha2 le_rfl

private lemma tayGBase_value (a : ℕ × ℕ) (s : Torus d L) (σ : Spatial.Config d L)
    (x : Torus d L) :
    (tayGBase a s).value σ x = Parisi.u σ a.1 a.2 x - Parisi.u σ a.1 a.2 (x + s) := by
  simp [tayGBase, tayGAtom, Form.value, tayU_move, sub_eq_add_neg]

private lemma tayGPhi_eq (b s : Torus d L) (a : ℕ × ℕ) :
    Parisi.tayGPhi b s a = fun σ y => (tayGBase a s).value σ (y + b) := by
  funext σ y
  rw [tayGBase_value]
  simp only [Parisi.tayGPhi, Spatial.phiDiff, Spatial.diff]

private lemma tayGPhi_odd (b s : Torus d L) (a : ℕ × ℕ) :
    IsOdd (b + b + s) (Parisi.tayGPhi b s a) := by
  unfold IsOdd
  intro σ x
  have e1 : x + x + (b + b + s) - (x + b) = x + b + s := by abel
  have e2 : x + x + (b + b + s) - (x + b + s) = x + b := by abel
  simp only [Parisi.tayGPhi, Spatial.phiDiff, Spatial.diff, tayU_flip, e1, e2]
  ring

public theorem TayGPhi : Parisi.TayGPhiStatement := by
  unfold Parisi.TayGPhiStatement
  intro d L hF _ b s a n R hb hs ha1 ha2
  obtain ⟨hW, -, -, -, -, -, hSh, -, -⟩ := hF
  refine ⟨?_, tayGPhi_odd b s a⟩
  have hbase : Parisi.tayRep n 1 (radius s) 2 (tayGBase a s).value := by
    unfold Parisi.tayRep
    refine ⟨tayGBase a s, tayGBase_valid a s n ha1 ha2, ?_, ?_, rfl⟩
    · simp [tayGBase]
    · norm_num [tayGBase, tayGAtom, Form.mass]
  have hshift := hSh n 1 (radius s) 2 (tayGBase a s).value b hbase
  have hfin := hW n 1 (radius s + radius b) n 1 (4 * R + 1) 2 2 _ hshift le_rfl le_rfl
    (by omega) le_rfl
  rw [tayGPhi_eq]
  exact hfin

end

end Parisi.TaylorExpansion.Proofs
