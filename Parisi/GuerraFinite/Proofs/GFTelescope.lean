module
public import Parisi.GuerraFinite.Statements.Covariance

namespace Parisi.GuerraFinite.Proofs

private theorem telescope_range (g : ℕ → ℝ) (r k : ℕ) (hk : k ≤ r) :
    ∑ i ∈ Finset.range r, (if i < k then g (i + 1) - g i else 0) = g k - g 0 := by
  have hfilt : ∑ i ∈ Finset.range r, (if i < k then g (i + 1) - g i else 0)
      = ∑ i ∈ (Finset.range r).filter (fun i => i < k), (g (i + 1) - g i) := by
    rw [Finset.sum_filter]
  have hf : (Finset.range r).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, hf, Finset.sum_range_sub g k]

public theorem GFTelescope : Parisi.GFTelescopeStatement := by
  intro r d k
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ n (h : n < r + 1), g n = d ⟨n, h⟩ :=
    ⟨fun n => if h : n < r + 1 then d ⟨n, h⟩ else 0, fun n h => by simp [h]⟩
  have hk : k.val ≤ r := by
    have := k.isLt
    omega
  have hg0 : g 0 = d 0 := hg 0 (by omega)
  have hgk : g k.val = d k := hg k.val k.isLt
  have hsum : ∀ i : Fin r, (if i.val < k.val then Parisi.gfGap d i else 0)
      = (fun j : ℕ => if j < k.val then g (j + 1) - g j else 0) i.val := by
    intro i
    have hi : i.val < r := i.isLt
    have h1 : g (i.val + 1) = d i.succ := hg (i.val + 1) (by omega)
    have h2 : g i.val = d i.castSucc := hg i.val (by omega)
    simp only [Parisi.gfGap, h1, h2]
  have hsum' : ∑ i : Fin r, (if i.val < k.val then Parisi.gfGap d i else 0)
      = ∑ i ∈ Finset.range r, (if i < k.val then g (i + 1) - g i else 0) :=
    (Finset.sum_congr rfl (fun i _ => hsum i)).trans
      (Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < k.val then g (j + 1) - g j else 0) r)
  rw [hsum', telescope_range g r k.val hk, hg0, hgk]
  ring

end Parisi.GuerraFinite.Proofs
