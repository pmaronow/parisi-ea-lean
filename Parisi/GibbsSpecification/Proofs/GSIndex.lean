module
public import Parisi.GibbsSpecification.Statements.Projection

namespace Parisi.GibbsSpecification.Proofs

private theorem gsBond_inj {d : Dim} {V : Type} [AddCommGroup V] (e : Axis d → V)
    (h : gsDirections e) {x y : V} {i j : Axis d}
    (hb : gsBond e h x i = gsBond e h y j) : x = y ∧ i = j := by
  have hp : gsPair e (x, i) = gsPair e (y, j) := congrArg Subtype.val hb
  have hq : (x, i) = (y, j) := h.2.2 hp
  exact Prod.mk.inj hq

private theorem gsPick_injective {d : Dim} {V : Type} [AddCommGroup V] (e : Axis d → V)
    (h : gsDirections e) : Function.Injective (gsPick e h) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ hxy
  cases a with
  | none =>
    cases b with
    | none =>
      have hxy' : (Sum.inr x : SpinGlass.Bond V ⊕ V) = Sum.inr y := hxy
      have hxy'' : x = y := Sum.inr.inj hxy'
      subst hxy''
      rfl
    | some j =>
      have hxy' : (Sum.inr x : SpinGlass.Bond V ⊕ V) = Sum.inl (gsBond e h y j) := hxy
      cases hxy'
  | some i =>
    cases b with
    | none =>
      have hxy' : (Sum.inl (gsBond e h x i) : SpinGlass.Bond V ⊕ V) = Sum.inr y := hxy
      cases hxy'
    | some j =>
      have hxy' : (Sum.inl (gsBond e h x i) : SpinGlass.Bond V ⊕ V) =
          Sum.inl (gsBond e h y j) := hxy
      obtain ⟨rfl, rfl⟩ := gsBond_inj e h (Sum.inl.inj hxy')
      rfl

private theorem gsIndex_value {d : Dim} {V : Type} [AddCommGroup V] (p : Parameters)
    (e : Axis d → V) (h : gsDirections e) (w : SpinGlass.Disorder V) (x : V)
    (j : Option (Axis d)) :
    gsRead p e w x j = gsScale p d j (w (gsPick e h (x, j))) := by
  cases j with
  | none => rfl
  | some i =>
    have hb : SpinGlass.bondValue w (gsPair e (x, i)) = w (Sum.inl (gsBond e h x i)) := by
      unfold SpinGlass.bondValue
      exact dite_eq_left (gsBond e h x i).property
    change SpinGlass.bondValue w (gsPair e (x, i)) / coupling p d =
      w (Sum.inl (gsBond e h x i)) / coupling p d
    rw [hb]

public theorem GSIndex : Parisi.GSIndexStatement := by
  intro p d V _ e h
  exact ⟨gsPick_injective e h, fun w x j => gsIndex_value p e h w x j⟩

end Parisi.GibbsSpecification.Proofs
