module
public import Parisi.PeriodicCompactness.Statements.Lift

namespace Parisi.PeriodicCompactness.Proofs

private theorem spin_out_mul {V : Type} (σ : V → Bool) (a b : V) (e : Sym2 V)
    (h : e = Sym2.mk a b) :
    SpinGlass.spin σ e.out.1 * SpinGlass.spin σ e.out.2 =
      SpinGlass.spin σ a * SpinGlass.spin σ b := by
  have h1 : Sym2.mk e.out.1 e.out.2 = e := Quot.out_eq e
  have h2 : Sym2.mk e.out.1 e.out.2 = Sym2.mk a b := h1.trans h
  rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3, h4]
  · rw [h3, h4, mul_comm]

private theorem sum_range_eq {P E : Type} (fP : Fintype P) (fE : Fintype E)
    (f : P → E) (hf : Function.Injective f) (G : E → ℝ)
    (hG : ∀ e, e ∉ Set.range f → G e = 0) :
    ∑ e, G e = ∑ p, G (f p) :=
  (Fintype.sum_of_injective f hf (fun p => G (f p)) G hG (fun _ => rfl)).symm

private theorem bond_term {d : Dim} {V : Type} [AddCommGroup V]
    (s : Axis d → V) (K : V → ℝ) (h : PcDirections s K) (ω : SpinGlass.Disorder V)
    (σ : V → Bool) (x : V) (i : Axis d) :
    ω (Sum.inl ⟨pcPair s (x, i), h.off x i⟩) *
        SpinGlass.spin σ (pcPair s (x, i)).out.1 * SpinGlass.spin σ (pcPair s (x, i)).out.2 =
      SpinGlass.bondValue ω (pcPair s (x, i)) * sign (σ x) * sign (σ (x + s i)) := by
  have hb : SpinGlass.bondValue ω (pcPair s (x, i)) =
      ω (Sum.inl ⟨pcPair s (x, i), h.off x i⟩) := by
    simp [SpinGlass.bondValue, h.off x i]
  rw [hb, mul_assoc, mul_assoc]
  congr 1
  exact spin_out_mul σ x (x + s i) (pcPair s (x, i)) rfl

private theorem finiteExponent_eq_sum {d : Dim} {V : Type} [Fintype V] [AddCommGroup V]
    (s : Axis d → V) (K : V → ℝ) (h : PcDirections s K) (ω : SpinGlass.Disorder V)
    (hω : ∀ e : SpinGlass.Bond V, e.val ∉ Set.range (pcPair s) → ω (Sum.inl e) = 0)
    (σ : V → Bool) :
    SpinGlass.finiteExponent ω σ =
      ∑ x, (SpinGlass.fieldValue ω x * sign (σ x) +
        ∑ i : Axis d, SpinGlass.bondValue ω (pcPair s (x, i)) * sign (σ x) *
          sign (σ (x + s i))) := by
  have hE : Function.Injective
      (fun p : V × Axis d => (⟨pcPair s p, h.off p.1 p.2⟩ : SpinGlass.Bond V)) := by
    intro p q hpq
    exact h.inj (congrArg Subtype.val hpq)
  have hG : ∀ e : SpinGlass.Bond V,
      e ∉ Set.range (fun p : V × Axis d => (⟨pcPair s p, h.off p.1 p.2⟩ : SpinGlass.Bond V)) →
        ω (Sum.inl e) * SpinGlass.spin σ e.val.out.1 * SpinGlass.spin σ e.val.out.2 = 0 := by
    intro e he
    have hne : e.val ∉ Set.range (pcPair s) := by
      rintro ⟨p, hp⟩
      exact he ⟨p, Subtype.ext hp⟩
    simp [hω e hne]
  unfold SpinGlass.finiteExponent
  rw [Finset.sum_add_distrib]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) rfl ?_)
  rw [sum_range_eq _ _ _ hE
    (fun e : SpinGlass.Bond V =>
      ω (Sum.inl e) * SpinGlass.spin σ e.val.out.1 * SpinGlass.spin σ e.val.out.2) hG,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  exact bond_term s K h ω σ x i

public theorem pcReindex : Parisi.pcReindexStatement := by
  unfold Parisi.pcReindexStatement
  intro d L h ω hω
  funext σ
  exact finiteExponent_eq_sum (pcTorusSteps d L) (torusK d L 0) h ω hω σ

end Parisi.PeriodicCompactness.Proofs
