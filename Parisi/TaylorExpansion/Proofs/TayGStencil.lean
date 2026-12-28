module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial
open scoped Classical

variable {d : Dim} {L : Side}

private lemma tgs_abs_u_le_one (σ : ℕ → Spin (Torus d L)) (i j : ℕ) (z : Torus d L) :
    |u σ i j z| ≤ 1 := by
  have key : ∀ a b : Bool, |sign a * sign b| ≤ 1 := by
    intro a b
    cases a <;> cases b <;> norm_num [sign]
  exact key (σ i z) (σ j z)

private lemma tgs_atSites (n i j : ℕ) (z : Torus d L) (hi : i < n) (hj : j < n) :
    Parisi.Spatial.AtSites n {z} (fun σ => u σ i j z) := by
  intro σ τ h
  have h1 := h i hi z (Finset.mem_singleton_self z)
  have h2 := h j hj z (Finset.mem_singleton_self z)
  show u σ i j z = u τ i j z
  unfold u
  rw [h1, h2]

private noncomputable def tgsAtom (c : Torus d L → ℝ) (i j : ℕ) (z : Torus d L) :
    Atom d L :=
  ⟨c z, {z}, fun σ => u σ i j z⟩

private noncomputable def tgsForm (c : Torus d L → ℝ) (i j : ℕ) : Form d L :=
  ⟨1, ((Finset.univ.filter fun z => c z ≠ 0).toList).map (tgsAtom c i j)⟩

private lemma tgs_mem_atoms (c : Torus d L → ℝ) (i j : ℕ) (a : Atom d L)
    (ha : a ∈ (tgsForm c i j).atoms) : ∃ z, c z ≠ 0 ∧ tgsAtom c i j z = a := by
  unfold tgsForm at ha
  rw [List.mem_map] at ha
  obtain ⟨z, hz, hza⟩ := ha
  rw [Finset.mem_toList, Finset.mem_filter] at hz
  exact ⟨z, hz.2, hza⟩

private lemma tgs_valid (c : Torus d L → ℝ) (n R i j : ℕ) (hi : i < n) (hj : j < n)
    (hR : ∀ z, c z ≠ 0 → radius z ≤ R) : (tgsForm c i j).Valid n R := by
  intro a ha
  obtain ⟨z, hz, rfl⟩ := tgs_mem_atoms c i j a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    exact tgs_abs_u_le_one σ i j z
  · exact tgs_atSites n i j z hi hj
  · show ({z} : Finset (Torus d L)).card ≤ 1
    exact (Finset.card_singleton z).le
  · intro x hx
    have hx' : x ∈ ({z} : Finset (Torus d L)) := hx
    rw [Finset.mem_singleton.1 hx']
    exact hR z hz

private lemma tgs_value (c : Torus d L → ℝ) (i j : ℕ) :
    (tgsForm c i j).value = fun σ x => ∑ z, c z * u σ i j (x + z) := by
  funext σ x
  have h1 : ((((Finset.univ.filter fun z => c z ≠ 0).toList.map (tgsAtom c i j)).map
      (fun a => a.scalar * a.test (move σ x)))).sum
      = ∑ z ∈ Finset.univ.filter (fun z => c z ≠ 0), c z * u σ i j (x + z) := by
    rw [List.map_map, Finset.sum_map_toList]
    rfl
  show ((((Finset.univ.filter fun z => c z ≠ 0).toList.map (tgsAtom c i j)).map
      (fun a => a.scalar * a.test (move σ x)))).sum = _
  rw [h1, Finset.sum_filter_of_ne]
  intro z _ hf hc
  exact hf (by rw [hc, zero_mul])

private lemma tgs_mass (c : Torus d L → ℝ) (i j : ℕ) :
    (tgsForm c i j).mass = ∑ z, |c z| := by
  have h1 : ((((Finset.univ.filter fun z => c z ≠ 0).toList.map (tgsAtom c i j)).map
      (fun a => |a.scalar|))).sum
      = ∑ z ∈ Finset.univ.filter (fun z => c z ≠ 0), |c z| := by
    rw [List.map_map, Finset.sum_map_toList]
    rfl
  show ((((Finset.univ.filter fun z => c z ≠ 0).toList.map (tgsAtom c i j)).map
      (fun a => |a.scalar|))).sum = _
  rw [h1, Finset.sum_filter_of_ne]
  intro z _ hf hc
  exact hf (by rw [hc, abs_zero])

public theorem TayGStencil : Parisi.TayGStencilStatement := by
  unfold Parisi.TayGStencilStatement
  intro d L _ n R i j c hi hj hsum hR
  refine ⟨tgsForm c i j, tgs_valid c n R i j hi hj hR, ?_, ?_, tgs_value c i j⟩
  · show (1 : ℕ) ≤ 1
    exact le_rfl
  · rw [tgs_mass]
    exact hsum

end Parisi.TaylorExpansion.Proofs
