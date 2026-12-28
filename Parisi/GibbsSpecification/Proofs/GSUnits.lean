module
public import Parisi.GibbsSpecification.Statements.Coordinates

namespace Parisi.GibbsSpecification.Proofs

private theorem signed_apply_axis {d : Parisi.Dim} {R : Type} [Ring R] (i k : Parisi.Axis d)
    (s : Bool) :
    Parisi.gsSigned (fun j : Parisi.Axis d => (Parisi.axis j : Parisi.Axis d → R)) (i, s) k
      = (if s then (1 : R) else -1) * (if k = i then 1 else 0) := by
  cases s <;> by_cases h : k = i <;> simp [Parisi.gsSigned, Parisi.axis, h]

private theorem signed_axis_injective {d : Parisi.Dim} {R : Type} [Ring R]
    (h0 : (1 : R) ≠ 0) (h1 : (1 : R) ≠ -1) :
    Function.Injective
      (Parisi.gsSigned (fun j : Parisi.Axis d => (Parisi.axis j : Parisi.Axis d → R))) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ hab
  have hc := congrFun hab i
  rw [signed_apply_axis, signed_apply_axis] at hc
  have hi : (if i = i then (1 : R) else 0) = 1 := by simp
  by_cases hij : i = j
  · subst j
    rw [hi, mul_one, mul_one] at hc
    cases s <;> cases t <;> first
      | rfl
      | (exfalso; apply h1; simpa using hc)
      | (exfalso; apply h1; simpa using hc.symm)
  · have hj : (if i = j then (1 : R) else 0) = 0 := by simp [hij]
    rw [hj, mul_zero, hi, mul_one] at hc
    exfalso
    apply h0
    cases s <;> simpa using hc

private theorem lattice_signed_injective (d : Parisi.Dim) :
    Function.Injective (Parisi.gsSigned (Parisi.gsLatticeStep d)) :=
  signed_axis_injective (d := d) (R := ℤ) (by norm_num) (by norm_num)

private theorem torus_signed_injective (d : Parisi.Dim) (n : ℕ) (hn : 0 < n) :
    Function.Injective (Parisi.gsSigned (Parisi.gsTorusStep d n)) := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  have h0 : (1 : ZMod (n + 2)) ≠ 0 := one_ne_zero
  have h1 : (1 : ZMod (n + 2)) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod (n + 2)) = 0 := by linear_combination h
    have h3 : ((2 : ℕ) : ZMod (n + 2)) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at h3
    have h4 := Nat.le_of_dvd (by norm_num) h3
    omega
  exact signed_axis_injective (d := d) h0 h1

public theorem GSUnits : Parisi.GSUnitsStatement := by
  unfold Parisi.GSUnitsStatement
  intro d
  exact ⟨lattice_signed_injective d, fun n hn => torus_signed_injective d n hn⟩

end Parisi.GibbsSpecification.Proofs
