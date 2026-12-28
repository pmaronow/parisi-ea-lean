module
public import Parisi.ExchangeScore.Statements.Endpoint

namespace Parisi.ExchangeScore.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

theorem amp_empty_const (i : System) :
    ∀ x y : Torus d L, amp d L i ∅ x = amp d L i ∅ y := by
  intro x y
  simp [amp]

theorem leafField_xsTreeSwap (e : Equiv.Perm (Torus d L)) (τ : Tree d L) (α : Leaves d) :
    leafField (xsTreeSwap e τ) α = fun x => leafField τ α (e x) :=
  rfl

theorem twist_swap_const (e : Equiv.Perm (Torus d L)) (he : ∀ x, e (e x) = x)
    (a : Vec d L) (ha : ∀ x y, a x = a y) (F : Vec d L) (c : Spin (Torus d L)) :
    twist a (fun x => F (e x)) c = twist a F (c ∘ e) := by
  unfold twist
  have hsum : ∑ x, a (e x) * F (e x) * sign (c x) = ∑ x, a x * F x * sign (c (e x)) := by
    have h := Equiv.sum_comp e (fun z => a z * F z * sign (c (e z)))
    simpa only [he] using h
  calc ∑ x, a x * F (e x) * sign (c x)
      = ∑ x, a (e x) * F (e x) * sign (c x) :=
        Finset.sum_congr rfl fun x _ => by rw [ha x (e x)]
    _ = ∑ x, a x * F x * sign (c (e x)) := hsum

theorem extra_xsTreeSwap (e : Equiv.Perm (Torus d L)) (he : ∀ x, e (e x) = x)
    (a : Vec d L) (ha : ∀ x y, a x = a y) (τ : Tree d L) (c : Spin (Torus d L)) :
    extra a (xsTreeSwap e τ) c = extra a τ (c ∘ e) := by
  unfold extra
  have hfun : (fun α : Leaves d => Real.exp (twist a (leafField (xsTreeSwap e τ) α) c)) =
      fun α : Leaves d => Real.exp (twist a (leafField τ α) (c ∘ e)) := by
    funext α
    rw [leafField_xsTreeSwap, twist_swap_const e he a ha (leafField τ α) c]
  exact congrArg (fun f : Leaves d → ℝ => ∫ α, f α ∂τ.1.toMeasure) hfun

public theorem XsOffsetSwap : Parisi.XsOffsetSwapStatement := by
  unfold Parisi.XsOffsetSwapStatement
  intro d L x y i τ c
  have he : ∀ z : Torus d L, Equiv.swap x y (Equiv.swap x y z) = z := fun z =>
    Equiv.swap_apply_self x y z
  exact congrArg Real.log
    (extra_xsTreeSwap (Equiv.swap x y) he (amp d L i ∅) (amp_empty_const i) τ c)

end Parisi.ExchangeScore.Proofs
