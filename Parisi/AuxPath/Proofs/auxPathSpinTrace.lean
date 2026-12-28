module
public import Parisi.AuxPath.Statements.Aggregate

namespace Parisi.AuxPath.Proofs

private lemma auxSpinColumn {α : Type} [Fintype α] (C : α → α → ℝ)
    (hsym : ∀ x y, C x y = C y x) (hid : ∀ x y, ∑ z, C x z * C z y = C x y) :
    ∀ y w, ∑ x, C x y * C x w = C y w := by
  intro y w
  rw [← hid y w]
  exact Finset.sum_congr rfl fun x _ => by rw [hsym x y]

private lemma auxSpinSqSum {α : Type} [Fintype α] (C : α → α → ℝ) (u : α → ℝ)
    (hsym : ∀ x y, C x y = C y x) (hid : ∀ x y, ∑ z, C x z * C z y = C x y) :
    ∑ x, (∑ y, C x y * u y) ^ 2 = ∑ x, ∑ y, C x y * (u x * u y) := by
  have hcol := auxSpinColumn C hsym hid
  calc ∑ x, (∑ y, C x y * u y) ^ 2
      = ∑ x, ∑ y, ∑ w, C x y * u y * (C x w * u w) :=
        Finset.sum_congr rfl fun x _ => by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ = ∑ y, ∑ x, ∑ w, C x y * u y * (C x w * u w) := Finset.sum_comm
    _ = ∑ y, ∑ w, ∑ x, C x y * u y * (C x w * u w) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ w, (∑ x, C x y * C x w) * (u y * u w) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ y, ∑ w, C y w * (u y * u w) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by
          rw [hcol y w]
    _ = ∑ x, ∑ y, C x y * (u x * u y) := rfl

private lemma auxSpinTraceAlg {α : Type} [Fintype α] (C S : α → α → ℝ) (g s : α → ℝ)
    (hsym : ∀ x y, C x y = C y x) (hid : ∀ x y, ∑ z, C x z * C z y = C x y) :
    ∑ x, (∑ y, C x y * (s y * g y)) ^ 2 + ∑ x, ∑ y, C x y * s y * (S y x - g y * g x) * s x =
      ∑ x, ∑ y, C x y * (S x y * (s x * s y)) := by
  have h1 : ∑ x, (∑ y, C x y * (s y * g y)) ^ 2 =
      ∑ x, ∑ y, C x y * ((s x * g x) * (s y * g y)) :=
    auxSpinSqSum C (fun y => s y * g y) hsym hid
  have key : ∀ x y, C x y * s y * (S y x - g y * g x) * s x =
      C x y * s x * S y x * s y - C x y * ((s x * g x) * (s y * g y)) :=
    fun x y => by ring
  have h2 : ∑ x, ∑ y, C x y * s y * (S y x - g y * g x) * s x =
      (∑ x, ∑ y, C x y * s x * S y x * s y) -
        ∑ x, ∑ y, C x y * ((s x * g x) * (s y * g y)) := by
    simp only [key, Finset.sum_sub_distrib]
  have h3 : ∑ x, ∑ y, C x y * s x * S y x * s y =
      ∑ x, ∑ y, C x y * (S x y * (s x * s y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsym q p]
    ring
  rw [h1, h2, h3]
  ring

public theorem auxPathSpinTrace : Parisi.auxPathSpinTraceStatement := by
  unfold Parisi.auxPathSpinTraceStatement
  intro _ p d L hS k z σ
  have hD : Parisi.Spatial.IsProjection (Parisi.Spatial.centered d L) := hS.2.2.2.2.2.1
  exact auxSpinTraceAlg (Parisi.Spatial.centered d L) (Parisi.Spatial.levelSpinPair p z k)
    (Parisi.Spatial.levelGradient p z k) (fun x => Parisi.sign (σ x))
    (fun x y => hD.1 x y) (fun x y => congrFun (congrFun hD.2.1 x) y)

end Parisi.AuxPath.Proofs
