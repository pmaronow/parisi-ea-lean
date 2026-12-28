module
public import Parisi.RetentionIdentity.Statements.Edges

namespace Parisi.RetentionIdentity.Proofs

private theorem riFiber_diag {V : Type} [Fintype V] [DecidableEq V]
    (hF : Parisi.riFiberStatement) (g : V → V → ℝ) (hz : ∀ i, g i i = 0)
    (b : Sym2 V) (hb : b.IsDiag) : Parisi.riFiber g b = 0 := by
  refine Sym2.ind (f := fun b => b.IsDiag → Parisi.riFiber g b = 0) ?_ b hb
  intro i j hij
  have hij' : i = j := Sym2.mk_isDiag_iff.mp hij
  rw [hF V g i j]
  simp only [hij', ↓reduceIte]
  exact hz _

private theorem riFiber_edge {V : Type} [Fintype V] [DecidableEq V]
    (hF : Parisi.riFiberStatement) (g : V → V → ℝ) (F : Parisi.Edge V → ℝ)
    (hg : ∀ (i j : V) (e : Parisi.Edge V), e.val = s(i, j) → g i j = F e)
    (b : Sym2 V) (hb : ¬ b.IsDiag) : Parisi.riFiber g b = 2 * F ⟨b, hb⟩ := by
  refine Sym2.ind (f := fun b => ∀ hb : ¬ b.IsDiag,
    Parisi.riFiber g b = 2 * F ⟨b, hb⟩) ?_ b hb
  intro i j hij
  rw [hF V g i j]
  by_cases hij' : i = j
  · exact absurd (Sym2.mk_isDiag_iff.mpr hij') hij
  · simp only [hij', ↓reduceIte]
    have h1 : g i j = F ⟨s(i, j), hij⟩ := hg i j ⟨s(i, j), hij⟩ rfl
    have h2 : g j i = F ⟨s(i, j), hij⟩ := hg j i ⟨s(i, j), hij⟩ Sym2.eq_swap
    rw [h1, h2]
    ring

public theorem riCountStep : Parisi.riCountStepStatement := by
  unfold Parisi.riCountStepStatement Parisi.riCountStatement
  intro hF V _ _ g F hz hg

  have hfib : ∑ b : Sym2 V, Parisi.riFiber g b = ∑ x : V × V, g x.1 x.2 :=
    Finset.sum_fiberwise Finset.univ (fun x : V × V => s(x.1, x.2)) (fun x => g x.1 x.2)

  have hd : ∑ b : {x : Sym2 V // x.IsDiag}, Parisi.riFiber g b.val = 0 :=
    Finset.sum_eq_zero (fun b _ => riFiber_diag hF g hz b.val b.property)
  have hsplit : ∑ b : Sym2 V, Parisi.riFiber g b =
      ∑ e : Parisi.Edge V, Parisi.riFiber g e.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun b : Sym2 V => b.IsDiag) (Parisi.riFiber g),
      hd, zero_add]
  have hval : ∑ e : Parisi.Edge V, Parisi.riFiber g e.val =
      ∑ e : Parisi.Edge V, 2 * F e :=
    Finset.sum_congr rfl (fun e _ => riFiber_edge hF g F hg e.val e.property)
  calc ∑ i, ∑ j, g i j = ∑ x : V × V, g x.1 x.2 :=
        (Fintype.sum_prod_type (fun x : V × V => g x.1 x.2)).symm
    _ = ∑ b : Sym2 V, Parisi.riFiber g b := hfib.symm
    _ = ∑ e : Parisi.Edge V, Parisi.riFiber g e.val := hsplit
    _ = ∑ e : Parisi.Edge V, 2 * F e := hval
    _ = 2 * ∑ e : Parisi.Edge V, F e := by rw [Finset.mul_sum]

end Parisi.RetentionIdentity.Proofs
