module
public import Parisi.GuerraFinite.Statements.Images

namespace Parisi.GuerraFinite.Proofs

private theorem treeLinear_select {V : Type} [Fintype V] {r : ℕ} (S : Parisi.GFCut r)
    (d : Fin (r+1) → ℝ) (c : Parisi.Spin V → V → ℝ) (x : Parisi.GFState V r)
    (z : Parisi.GFMarks V r) (hx : ∀ i, Parisi.Cascade.child x.1 i ∈ S i) :
    ∑ p : Parisi.GFNodes S × V,
        (if Parisi.Cascade.child x.1 p.1.1 = p.1.2.val then
          Real.sqrt (Parisi.gfGap d p.1.1) * c x.2 p.2 else 0) * Parisi.gfSelect S z p
      = ∑ j : Fin r, Real.sqrt (Parisi.gfGap d j) *
          ∑ k : V, c x.2 k * z j (Parisi.Cascade.child x.1 j) k := by
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single (⟨Parisi.Cascade.child x.1 j, hx j⟩ : ↥(S j))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Parisi.gfSelect, ite_true]
    ring
  · intro h hh
    have hne : Parisi.Cascade.child x.1 j ≠ h.val := fun e => hh (Subtype.ext e.symm)
    exact Finset.sum_eq_zero fun k _ => by simp [hne]

private theorem treeLinear_walk {V : Type} [Fintype V] {r : ℕ} (c : V → ℝ) (s : ℝ)
    (w : V → ℝ) (g : Fin r → ℝ) (y : Fin r → V → ℝ) :
    ∑ i, c i * (s * w i + ∑ j, g j * y j i)
      = ∑ i, s * c i * w i + ∑ j, g j * ∑ i, c i * y j i := by
  have h2 : ∑ i, ∑ j, c i * (g j * y j i) = ∑ j, g j * ∑ i, c i * y j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h1 : ∑ i, c i * (s * w i + ∑ j, g j * y j i)
      = ∑ i, s * c i * w i + ∑ i, ∑ j, c i * (g j * y j i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
    ring
  rw [h1, h2]

public theorem GFTreeLinear : Parisi.GFTreeLinearStatement := by
  intro V _ r S d c ω x hx
  rw [Parisi.Local.lin, Fintype.sum_sum_type]
  show ∑ i, c x.2 i * (Real.sqrt (d 0) * ω.1 i +
        ∑ j : Fin r, Real.sqrt (Parisi.gfGap d j) * ω.2 j (Parisi.Cascade.child x.1 j) i)
      = ∑ i, Real.sqrt (d 0) * c x.2 i * ω.1 i +
        ∑ p : Parisi.GFNodes S × V,
          (if Parisi.Cascade.child x.1 p.1.1 = p.1.2.val then
            Real.sqrt (Parisi.gfGap d p.1.1) * c x.2 p.2 else 0) * Parisi.gfSelect S ω.2 p
  rw [treeLinear_select S d c x ω.2 hx]
  exact treeLinear_walk (c x.2) (Real.sqrt (d 0)) ω.1 (fun j => Real.sqrt (Parisi.gfGap d j))
    (fun j i => ω.2 j (Parisi.Cascade.child x.1 j) i)

end Parisi.GuerraFinite.Proofs
