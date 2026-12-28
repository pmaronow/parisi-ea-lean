module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

open Parisi Parisi.Spatial

private theorem gcRestore_first_smul {d : Dim} {L : Side} (t : ℝ) {F : Test d L}
    (hF : First 2 F) : First 2 (fun σ => t * F σ) := by
  intro σ τ h
  show t * F σ = t * F τ
  rw [hF σ τ h]

private theorem gcRestore_first_add {d : Dim} {L : Side} {F G : Test d L}
    (hF : First 2 F) (hG : First 2 G) : First 2 (fun σ => F σ + G σ) := by
  intro σ τ h
  show F σ + G σ = F τ + G τ
  rw [hF σ τ h, hG σ τ h]

private theorem gcRestore_first_const {d : Dim} {L : Side} (c : ℝ) :
    First 2 (fun _ : Config d L => c) := by
  intro σ τ _
  rfl

private theorem gcRestore_sq_bound (a b r : ℝ) (h : (a - b) ^ 2 ≤ 4 * r) :
    a ^ 2 ≤ 2 * b ^ 2 + 8 * r := by
  nlinarith [sq_nonneg (a - 2 * b)]

private theorem gcRestore_side {p : Parameters} {d : Dim} {L : Side}
    (hE : GcExpectation p d L) (i : System) (B : Finset (Torus d L))
    (F G : Test d L) (r : ℝ)
    (hF : First 2 (gcSquare F)) (hG : First 2 (gcSquare G))
    (h : ∀ σ, (F σ - G σ) ^ 2 ≤ 4 * r) :
    expect p i B (gcSquare F) ≤ 2 * expect p i B (gcSquare G) + 8 * r := by

  have hpt : ∀ σ, gcSquare F σ ≤ (fun σ => 2 * gcSquare G σ + 8 * r) σ :=
    fun σ => gcRestore_sq_bound (F σ) (G σ) r (h σ)
  have hU : First 2 (fun σ => 2 * gcSquare G σ + 8 * r) :=
    gcRestore_first_add (gcRestore_first_smul 2 hG) (gcRestore_first_const (d := d) (L := L) (8 * r))
  have hmono : expect p i B (gcSquare F) ≤ expect p i B (fun σ => 2 * gcSquare G σ + 8 * r) :=
    hE.mono i B (gcSquare F) (fun σ => 2 * gcSquare G σ + 8 * r) hF hU hpt
  have hadd : expect p i B (fun σ => 2 * gcSquare G σ + 8 * r)
      = expect p i B (fun σ => 2 * gcSquare G σ) + expect p i B (fun _ => 8 * r) :=
    hE.add i B _ _ (gcRestore_first_smul 2 hG) (gcRestore_first_const (d := d) (L := L) (8 * r))
  have hsm : expect p i B (fun σ => 2 * gcSquare G σ) = 2 * expect p i B (gcSquare G) :=
    hE.smul i B 2 (gcSquare G) hG
  have hc : expect p i B (fun _ => 8 * r) = 8 * r := hE.const i B (8 * r)
  linarith

public theorem gcRestore : Parisi.gcRestoreStatement := by
  intro p d L hE i B F G r hF hG h
  refine ⟨gcRestore_side hE i B F G r hF hG h, gcRestore_side hE i B G F r hG hF ?_⟩
  intro σ
  rw [show G σ - F σ = -(F σ - G σ) by ring, neg_sq]
  exact h σ

end Parisi.GrowingComparison.Proofs
