module
public import Parisi.AuxLevel.Statements.Isolation

namespace Parisi.AuxLevel.Proofs

private theorem alc_pair_symm {T : Type} [Fintype T] (C : T → T → ℝ)
    (hsym : ∀ x y, C x y = C y x) (a b : T → ℝ) :
    ∑ x, (∑ y, C x y * a y) * b x = ∑ y, a y * ∑ z, C y z * b z := by
  calc ∑ x, (∑ y, C x y * a y) * b x
      = ∑ x, ∑ y, C x y * a y * b x :=
        Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ y, ∑ x, C x y * a y * b x := Finset.sum_comm
    _ = ∑ y, a y * ∑ z, C y z * b z :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by
            rw [hsym x y]
            ring

private theorem alc_quad {T : Type} [Fintype T] (C : T → T → ℝ)
    (hsym : ∀ x y, C x y = C y x) (hmul : ∀ y z, ∑ w, C y w * C w z = C y z)
    (a b : T → ℝ) :
    ∑ x, (∑ y, C x y * a y) * (∑ z, C x z * b z) = ∑ y, a y * ∑ z, C y z * b z := by
  have hW : ∀ y, ∑ x, C y x * (∑ z, C x z * b z) = ∑ z, C y z * b z := by
    intro y
    calc ∑ x, C y x * (∑ z, C x z * b z)
        = ∑ x, ∑ z, C y x * C x z * b z :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ z, ∑ x, C y x * C x z * b z := Finset.sum_comm
      _ = ∑ z, (∑ x, C y x * C x z) * b z :=
          Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
      _ = ∑ z, C y z * b z :=
          Finset.sum_congr rfl fun z _ => by rw [hmul y z]
  calc ∑ x, (∑ y, C x y * a y) * (∑ z, C x z * b z)
      = ∑ x, ∑ y, a y * (C x y * ∑ z, C x z * b z) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y, ∑ x, a y * (C x y * ∑ z, C x z * b z) := Finset.sum_comm
    _ = ∑ y, a y * ∑ x, C x y * ∑ z, C x z * b z :=
        Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ = ∑ y, a y * ∑ z, C y z * b z :=
        Finset.sum_congr rfl fun y _ => by
          congr 1
          rw [← hW y]
          exact Finset.sum_congr rfl fun x _ => by rw [hsym x y]

private theorem alc_core {T : Type} [Fintype T] (C : T → T → ℝ)
    (hsym : ∀ x y, C x y = C y x) (hmul : ∀ y z, ∑ w, C y w * C w z = C y z)
    (s g v : T → ℝ) :
    ∑ x, s x * (∑ y, C x y * (s y * g y)) * v x
      = ∑ x, (∑ y, C x y * (s y * g y)) * (∑ y, C x y * (s y * v y)) := by
  calc ∑ x, s x * (∑ y, C x y * (s y * g y)) * v x
      = ∑ x, (∑ y, C x y * (s y * g y)) * (s x * v x) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ y, (s y * g y) * ∑ z, C y z * (s z * v z) :=
        alc_pair_symm C hsym (fun y => s y * g y) (fun x => s x * v x)
    _ = ∑ x, (∑ y, C x y * (s y * g y)) * (∑ z, C x z * (s z * v z)) :=
        (alc_quad C hsym hmul (fun y => s y * g y) (fun x => s x * v x)).symm

public theorem ALCancel : Parisi.ALCancelStatement := by
  unfold Parisi.ALCancelStatement Parisi.alCancel
  intro p d L hS j σ z v
  have hD : Parisi.Spatial.IsProjection (Parisi.Spatial.centered d L) := hS.2.2.2.2.2.1
  have hsym : ∀ x y, Parisi.Spatial.centered d L x y = Parisi.Spatial.centered d L y x :=
    hD.1
  have hmul : ∀ y z, ∑ w, Parisi.Spatial.centered d L y w * Parisi.Spatial.centered d L w z
      = Parisi.Spatial.centered d L y z :=
    fun y z => congrFun (congrFun hD.2.1 y) z
  exact alc_core (Parisi.Spatial.centered d L) hsym hmul (fun x => Parisi.sign (σ x))
    (Parisi.Spatial.levelGradient p z j) v

end Parisi.AuxLevel.Proofs
