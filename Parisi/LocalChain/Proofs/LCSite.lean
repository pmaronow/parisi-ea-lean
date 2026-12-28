module
public import Parisi.LocalChain.Statements.Rows

namespace Parisi.LocalChain.Proofs

private theorem u_abs_le_one {d : Dim} {L : Side} (σ : ℕ → Spin (Torus d L))
    (a b : ℕ) (z : Torus d L) : |Parisi.u σ a b z| ≤ 1 := by
  unfold Parisi.u Parisi.sign
  split_ifs <;> norm_num

private theorem u_congr {d : Dim} {L : Side} (n a b : ℕ) (z : Torus d L)
    (ha : a < n) (hb : b < n) (σ τ : ℕ → Spin (Torus d L))
    (h : ∀ i < n, ∀ x ∈ ({z} : Finset (Torus d L)), σ i x = τ i x) :
    Parisi.u σ a b z = Parisi.u τ a b z := by
  have h1 : σ a z = τ a z := h a ha z (Finset.mem_singleton_self z)
  have h2 : σ b z = τ b z := h b hb z (Finset.mem_singleton_self z)
  unfold Parisi.u
  rw [h1, h2]

private theorem lcSite_valid {d : Dim} {L : Side} (a b n R : ℕ) (z : Torus d L)
    (ha : a < n) (hb : b < n) (hz : Parisi.Spatial.radius z ≤ R) :
    (Parisi.lcSite a b z).Valid n R := by
  unfold Parisi.Spatial.Form.Valid Parisi.lcSite
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    exact u_abs_le_one σ a b z
  · intro σ τ h
    exact u_congr n a b z ha hb σ τ h
  · simp
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hz

private theorem lcSite_mass {d : Dim} {L : Side} (a b : ℕ) (z : Torus d L) :
    (Parisi.lcSite a b z).mass = 1 := by
  simp [Parisi.lcSite, Parisi.Spatial.Form.mass]

private theorem lcSite_value {d : Dim} {L : Side} (a b : ℕ) (z : Torus d L)
    (σ : ℕ → Spin (Torus d L)) (x : Torus d L) :
    (Parisi.lcSite a b z).value σ x = Parisi.u σ a b (x + z) := by
  simp only [Parisi.lcSite, Parisi.Spatial.Form.value, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, one_mul, add_zero]
  rfl

public theorem LCSite : Parisi.LCSiteStatement := by
  intro d L a b n R z
  refine ⟨fun ha hb hz => lcSite_valid a b n R z ha hb hz, lcSite_mass a b z, ?_⟩
  intro σ x
  exact lcSite_value a b z σ x

end Parisi.LocalChain.Proofs

public theorem Parisi.LCSite : Parisi.LCSiteStatement :=
  Parisi.LocalChain.Proofs.LCSite
