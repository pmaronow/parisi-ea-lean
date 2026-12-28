module
public import Parisi.PeriodicCompactness.Statements.Coordinates

namespace Parisi.PeriodicCompactness.Proofs

private theorem pcIndex_injective {V : Type} [AddCommGroup V] {d : Parisi.Dim}
    {s : Parisi.Axis d → V} {K : V → ℝ} (h : Parisi.PcDirections s K) :
    Function.Injective (Parisi.pcIndex h) := by
  intro a b hab
  rcases a with ⟨x, _ | i⟩ <;> rcases b with ⟨y, _ | j⟩
  ·
    have hxy : (Sum.inr x : SpinGlass.Bond V ⊕ V) = Sum.inr y := hab
    have hxy' : x = y := Sum.inr.inj hxy
    subst hxy'
    rfl
  ·
    have hxy : (Sum.inr x : SpinGlass.Bond V ⊕ V) =
        Sum.inl ⟨Parisi.pcPair s (y, j), h.off y j⟩ := hab
    exact absurd hxy Sum.inr_ne_inl
  ·
    have hxy : (Sum.inl ⟨Parisi.pcPair s (x, i), h.off x i⟩ : SpinGlass.Bond V ⊕ V) =
        Sum.inr y := hab
    exact absurd hxy Sum.inl_ne_inr
  ·
    have hxy : (Sum.inl ⟨Parisi.pcPair s (x, i), h.off x i⟩ : SpinGlass.Bond V ⊕ V) =
        Sum.inl ⟨Parisi.pcPair s (y, j), h.off y j⟩ := hab
    have he : Parisi.pcPair s (x, i) = Parisi.pcPair s (y, j) :=
      congrArg Subtype.val (Sum.inl.inj hxy)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.inj he)
    rfl

private theorem pcRead_eq {V : Type} [AddCommGroup V] (p : Parisi.Parameters) {d : Parisi.Dim}
    {s : Parisi.Axis d → V} {K : V → ℝ} (h : Parisi.PcDirections s K)
    (ω : SpinGlass.Disorder V) :
    Parisi.pcRead p s ω = fun x j => Parisi.pcScale p d j (ω (Parisi.pcIndex h (x, j))) := by
  funext x j
  cases j with
  | none => rfl
  | some i =>
    have hb : SpinGlass.bondValue ω (Parisi.pcPair s (x, i)) =
        ω (Sum.inl ⟨Parisi.pcPair s (x, i), h.off x i⟩) := by
      simp only [SpinGlass.bondValue, dite_eq_left (h.off x i)]
    show Parisi.pcScale p d (some i) (SpinGlass.bondValue ω (Parisi.pcPair s (x, i))) =
      Parisi.pcScale p d (some i) (ω (Parisi.pcIndex h (x, some i)))
    rw [hb]
    rfl

public theorem pcIndex : Parisi.pcIndexStatement := by
  unfold Parisi.pcIndexStatement
  intro p d V _ s K h
  exact ⟨pcIndex_injective h, fun ω => pcRead_eq p h ω⟩

end Parisi.PeriodicCompactness.Proofs
