module
public import Parisi.GibbsSpecification.Statements.Coordinates

namespace Parisi.GibbsSpecification.Proofs

private theorem gsSigned_ne_zero_of_injective {d : Dim} {V : Type} [AddCommGroup V]
    (e : Axis d → V) (hinj : Function.Injective (gsSigned e)) (i : Axis d) : e i ≠ 0 := by
  intro hi
  have h1 : gsSigned e (i, true) = gsSigned e (i, false) := by
    simp [gsSigned, hi]
  have h2 := congrArg Prod.snd (hinj h1)
  simp at h2

private theorem gsPair_injective_of_signed {d : Dim} {V : Type} [AddCommGroup V]
    (e : Axis d → V) (hinj : Function.Injective (gsSigned e)) :
    Function.Injective (gsPair e) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hxy
  simp only [gsPair] at hxy
  rcases Sym2.eq_iff.mp hxy with ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩
  · subst hxy1
    have hej : e i = e j := add_left_cancel hxy2
    have h3 : gsSigned e (i, true) = gsSigned e (j, true) := by
      simp [gsSigned, hej]
    have hij : i = j := congrArg Prod.fst (hinj h3)
    subst hij
    rfl
  · subst hxy2
    have h0 : e i + e j = 0 := by
      apply add_left_cancel (a := x)
      rw [add_zero, ← add_assoc]
      exact hxy1.symm
    have hei : e i = -e j := eq_neg_of_add_eq_zero_left h0
    have h2 : gsSigned e (i, true) = gsSigned e (j, false) := by
      simp [gsSigned, hei]
    have h4 := congrArg Prod.snd (hinj h2)
    simp at h4

public theorem GSPair : Parisi.GSPairStatement := by
  unfold Parisi.GSPairStatement
  intro d V _ e hinj
  unfold gsDirections
  exact ⟨hinj, fun i => gsSigned_ne_zero_of_injective e hinj i,
    gsPair_injective_of_signed e hinj⟩

end Parisi.GibbsSpecification.Proofs
