module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private theorem entry_eq_edge_sum (V : Type) [Fintype V] [DecidableEq V] (F : V → V → ℝ)
    (g : Parisi.Edge V → ℝ) (hdiag : ∀ i, F i i = 0)
    (hg : ∀ i j (e : Parisi.Edge V), e.val = s(i, j) → g e = F i j) (i j : V) :
    F i j = ∑ e : Parisi.Edge V, if s(i, j) = e.val then g e else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [hdiag i]
    symm
    apply Finset.sum_eq_zero
    intro e _
    have hne : ¬ (s(i, i) = e.val) := by
      intro heq
      apply e.property
      rw [← heq]
      exact Sym2.mk_isDiag_iff.mpr rfl
    simp [hne]
  · have hnd : ¬ (s(i, j) : Sym2 V).IsDiag := fun h => hij (Sym2.mk_isDiag_iff.mp h)
    have h0 : ∀ e ∈ (Finset.univ : Finset (Parisi.Edge V)),
        e ≠ ⟨s(i, j), hnd⟩ → (if s(i, j) = e.val then g e else 0) = 0 := by
      intro e _ hne
      have hne' : ¬ (s(i, j) = e.val) := fun heq => hne (Subtype.ext heq.symm)
      simp [hne']
    have h1 : (⟨s(i, j), hnd⟩ : Parisi.Edge V) ∉ (Finset.univ : Finset (Parisi.Edge V)) →
        (if s(i, j) = (⟨s(i, j), hnd⟩ : Parisi.Edge V).val then g ⟨s(i, j), hnd⟩ else 0) = 0 :=
      fun h => absurd (Finset.mem_univ _) h
    rw [Finset.sum_eq_single (⟨s(i, j), hnd⟩ : Parisi.Edge V) h0 h1]
    have hgF : g ⟨s(i, j), hnd⟩ = F i j := hg i j _ rfl
    simp [hgF]

public theorem SensDoubleStep : Parisi.SensDoubleStepStatement := by
  unfold Parisi.SensDoubleStepStatement Parisi.SensDoubleStatement
  intro hmult V _ _ F g hdiag hg
  have hF : ∀ i j, F i j = ∑ e : Parisi.Edge V, if s(i, j) = e.val then g e else 0 :=
    fun i j => entry_eq_edge_sum V F g hdiag hg i j
  have hsum : ∑ i : V, ∑ j : V, F i j =
      ∑ e : Parisi.Edge V, ∑ i : V, ∑ j : V, (if s(i, j) = e.val then g e else 0) := by
    calc ∑ i : V, ∑ j : V, F i j
        = ∑ i : V, ∑ j : V, ∑ e : Parisi.Edge V, (if s(i, j) = e.val then g e else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hF i j
      _ = ∑ i : V, ∑ e : Parisi.Edge V, ∑ j : V, (if s(i, j) = e.val then g e else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ e : Parisi.Edge V, ∑ i : V, ∑ j : V, (if s(i, j) = e.val then g e else 0) :=
          Finset.sum_comm
  have key : ∀ e : Parisi.Edge V,
      ∑ i : V, ∑ j : V, (if s(i, j) = e.val then g e else 0) =
        (∑ i : V, ∑ j : V, if s(i, j) = e.val then (1 : ℝ) else 0) * g e := by
    intro e
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_mul, one_mul, zero_mul]
  rw [hsum]
  calc 2 * ∑ e : Parisi.Edge V, g e
      = ∑ e : Parisi.Edge V, (∑ i : V, ∑ j : V, if s(i, j) = e.val then (1 : ℝ) else 0) * g e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hmult V e]
    _ = ∑ e : Parisi.Edge V, ∑ i : V, ∑ j : V, (if s(i, j) = e.val then g e else 0) :=
        Finset.sum_congr rfl fun e _ => (key e).symm

end Parisi.Sensitivity.Proofs
