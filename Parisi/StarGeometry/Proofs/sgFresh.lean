module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private def freshP {n m : ℕ} {d : Parisi.Dim} (h : n + m < d.val) (i : Fin n) :
    Parisi.Axis d :=
  ⟨1 + i.val, by have := i.isLt; omega⟩

private def freshQ {n m : ℕ} {d : Parisi.Dim} (h : n + m < d.val) (j : Fin m) :
    Parisi.Axis d :=
  ⟨1 + n + j.val, by have := j.isLt; omega⟩

private theorem freshP_injective {n m : ℕ} {d : Parisi.Dim} (h : n + m < d.val) :
    Function.Injective (freshP (d := d) h) := by
  intro a b hab
  have h1 : 1 + a.val = 1 + b.val := congrArg Fin.val hab
  exact Fin.ext (by omega)

private theorem freshQ_injective {n m : ℕ} {d : Parisi.Dim} (h : n + m < d.val) :
    Function.Injective (freshQ (d := d) (n := n) h) := by
  intro a b hab
  have h1 : 1 + n + a.val = 1 + n + b.val := congrArg Fin.val hab
  exact Fin.ext (by omega)

private theorem freshP_ne_zero {n m : ℕ} {d : Parisi.Dim} (h : n + m < d.val) (i : Fin n) :
    (freshP h i).val ≠ 0 := by
  show 1 + i.val ≠ 0
  omega

private theorem freshQ_ne_zero {n m : ℕ} {d : Parisi.Dim} (h : n + m < d.val) (j : Fin m) :
    (freshQ (n := n) h j).val ≠ 0 := by
  show 1 + n + j.val ≠ 0
  omega

private theorem freshP_ne_freshQ {n m : ℕ} {d : Parisi.Dim} (h : n + m < d.val)
    (i : Fin n) (j : Fin m) : freshP h i ≠ freshQ (n := n) h j := by
  intro heq
  have h1 : 1 + i.val = 1 + n + j.val := congrArg Fin.val heq
  have := i.isLt
  omega

public theorem sgFresh : Parisi.sgFreshStatement := by
  intro d m n h
  refine ⟨fun i => freshP h i, fun j => freshQ (n := n) h j, ?_⟩
  unfold Parisi.sgFresh
  exact ⟨freshP_injective h, freshQ_injective h, freshP_ne_zero h,
    freshQ_ne_zero h, freshP_ne_freshQ h⟩

end Parisi.StarGeometry.Proofs
