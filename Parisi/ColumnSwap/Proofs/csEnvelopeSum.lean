module
public import Parisi.ColumnSwap.Statements.Schur

namespace Parisi.ColumnSwap.Proofs

open Parisi.Spatial Parisi.ColumnSwap

variable {d : Dim} {L : Side}

private lemma csEnv_list_swap (g : Torus d L → Atom d L → ℝ) :
    ∀ l : List (Atom d L),
      ∑ h, (l.map (g h)).sum = (l.map fun a => ∑ h, g h a).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, csEnv_list_swap g l]

private lemma csEnv_charge_sum (b s : Torus d L) (a : Atom d L) :
    ∑ h, charge b s h a = 2 * |a.scalar| * ((offsets b s a.offsets).card : ℝ) := by
  unfold charge
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma csEnv_atom_le (w : ℕ) (b s : Torus d L) (a : Atom d L)
    (hA : (offsets b s a.offsets).card ≤ 2 * w) :
    ∑ h, charge b s h a ≤ 4 * (w : ℝ) * |a.scalar| := by
  rw [csEnv_charge_sum]
  have hc : ((offsets b s a.offsets).card : ℝ) ≤ 2 * (w : ℝ) := by
    exact_mod_cast hA
  calc 2 * |a.scalar| * ((offsets b s a.offsets).card : ℝ)
      ≤ 2 * |a.scalar| * (2 * (w : ℝ)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * (w : ℝ) * |a.scalar| := by ring

private lemma csEnv_list_le (w : ℕ) (b s : Torus d L) :
    ∀ l : List (Atom d L), (∀ a ∈ l, (offsets b s a.offsets).card ≤ 2 * w) →
      (l.map fun a => ∑ h, charge b s h a).sum ≤ (l.map fun a => 4 * (w : ℝ) * |a.scalar|).sum
  | [], _ => by simp
  | a :: l, hA => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (csEnv_atom_le w b s a (hA a (by simp)))
      (csEnv_list_le w b s l fun x hx => hA x (by simp [hx]))

private lemma csEnv_list_mul (k : ℝ) :
    ∀ l : List (Atom d L), (l.map fun a => k * |a.scalar|).sum = k * (l.map fun a => |a.scalar|).sum
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [csEnv_list_mul k l]
    ring

public theorem csEnvelopeSum : Parisi.csEnvelopeSumStatement := by
  unfold Parisi.csEnvelopeSumStatement
  intro d L C b s hm hA
  have hsum : ∑ h, envelope C b s h = (C.atoms.map fun a => ∑ h, charge b s h a).sum := by
    unfold envelope
    exact csEnv_list_swap (charge b s) C.atoms
  rw [hsum]
  have h1 := csEnv_list_le C.width b s C.atoms hA
  rw [csEnv_list_mul (4 * (C.width : ℝ)) C.atoms] at h1
  have hm' : (C.atoms.map fun a => |a.scalar|).sum ≤ 1 := hm
  have hw : (0 : ℝ) ≤ 4 * (C.width : ℝ) := by positivity
  calc (C.atoms.map fun a => ∑ h, charge b s h a).sum
      ≤ 4 * (C.width : ℝ) * (C.atoms.map fun a => |a.scalar|).sum := h1
    _ ≤ 4 * (C.width : ℝ) * 1 := mul_le_mul_of_nonneg_left hm' hw
    _ = 4 * (C.width : ℝ) := mul_one _

end Parisi.ColumnSwap.Proofs
