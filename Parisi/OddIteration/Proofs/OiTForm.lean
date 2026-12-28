module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open Parisi.Spatial

private theorem atom_test_move_eq {d : Dim} {L : Side} (n : ℕ) (a : Atom d L)
    (ha : AtSites n a.offsets a.test) (x : Torus d L) (σ τ : Config d L)
    (h : ∀ i < n, σ i = τ i) :
    a.test (move σ x) = a.test (move τ x) := by
  apply ha
  intro i hi y _
  exact congrArg (fun s : Spin (Torus d L) => s (x + y)) (h i hi)

private theorem abs_atom_sum_le {d : Dim} {L : Side} (σ : Config d L) (x : Torus d L)
    (l : List (Atom d L)) (h : ∀ a ∈ l, UnitTest a.test) :
    |(l.map fun a => a.scalar * a.test (move σ x)).sum| ≤
      (l.map fun a => |a.scalar|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : |a.scalar * a.test (move σ x)| ≤ |a.scalar| := by
      rw [abs_mul]
      have h2 : |a.test (move σ x)| ≤ 1 := h a (by simp) (move σ x)
      calc |a.scalar| * |a.test (move σ x)| ≤ |a.scalar| * 1 :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = |a.scalar| := mul_one _
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add h1 ih')

private theorem form_value_first {d : Dim} {L : Side} (F : Form d L) (n R : ℕ)
    (hF : F.Valid n R) : FieldFirst n F.value := by
  intro x σ τ h
  show (F.atoms.map fun a => a.scalar * a.test (move σ x)).sum =
    (F.atoms.map fun a => a.scalar * a.test (move τ x)).sum
  congr 1
  apply List.map_congr_left
  intro a ha
  have hat : AtSites n a.offsets a.test := (hF a ha).2.1
  show a.scalar * a.test (move σ x) = a.scalar * a.test (move τ x)
  rw [atom_test_move_eq n a hat x σ τ h]

public theorem OiTForm : Parisi.oiTFormStatement := by
  unfold Parisi.oiTFormStatement Parisi.oiFormFirstStatement
  refine ⟨fun d L F n R hF => form_value_first F n R hF, ?_⟩
  intro d L F n R hS σ x
  have hunit : ∀ a ∈ F.atoms, UnitTest a.test := fun a ha => (hS.1 a ha).1
  have hb := abs_atom_sum_le σ x F.atoms hunit
  have hm : (F.atoms.map fun a => |a.scalar|).sum ≤ 1 := hS.2
  show |(F.atoms.map fun a => a.scalar * a.test (move σ x)).sum| ≤ 1
  exact hb.trans hm

end Parisi.OddIteration.Proofs
