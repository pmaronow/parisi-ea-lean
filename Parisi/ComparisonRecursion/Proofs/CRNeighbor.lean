module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

open Parisi.Spatial

private noncomputable def nbrAtom (d : Dim) (L : Side) (a a' : ℕ) (y : Torus d L) : Atom d L :=
  ⟨(2 * (d.val : ℝ))⁻¹, {y}, fun σ => Parisi.u σ a a' y⟩

private noncomputable def nbrForm (d : Dim) (L : Side) (a a' : ℕ) (b : Torus d L) : Form d L :=
  ⟨1, (Parisi.neighbors b).val.toList.map (nbrAtom d L a a')⟩

private lemma unit_u {d : Dim} {L : Side} (σ : ℕ → Spin (Torus d L)) (i j : ℕ)
    (y : Torus d L) : |Parisi.u σ i j y| ≤ 1 := by
  unfold Parisi.u Parisi.sign
  split_ifs <;> norm_num

private lemma atSites_u {d : Dim} {L : Side} {n a a' : ℕ} (ha : a < n) (ha' : a' < n)
    (y : Torus d L) : AtSites n {y} (fun σ => Parisi.u σ a a' y) := by
  intro σ τ h
  have h1 := h a ha y (Finset.mem_singleton_self y)
  have h2 := h a' ha' y (Finset.mem_singleton_self y)
  simp only [Parisi.u, h1, h2]

private lemma u_move {d : Dim} {L : Side} (σ : ℕ → Spin (Torus d L)) (a a' : ℕ)
    (y : Torus d L) : Parisi.u (move σ 0) a a' y = Parisi.u σ a a' y := by
  simp [Parisi.u, move]

private lemma radius_nbr {d : Dim} {L : Side} {R : ℕ} {b y : Torus d L}
    (htri : ∀ x y z : Torus d L, torusDist x z ≤ torusDist x y + torusDist y z)
    (hb : radius b ≤ R) (hy : torusDist b y = 1) : radius y ≤ R + 1 := by
  have h := htri 0 b y
  unfold radius at hb ⊢
  omega

public theorem CRNeighbor : Parisi.CRNeighborStatement := by
  unfold Parisi.CRNeighborStatement Parisi.crRep
  intro geo d L n R a a' b ha ha' hb
  obtain ⟨hG, -, -, hN, -, -, -, -⟩ := (geo d).2.2 L
  have htri : ∀ x y z : Torus d L, torusDist x z ≤ torusDist x y + torusDist y z :=
    hG.2.2.1
  have hd : (0 : ℝ) < d.val := by exact_mod_cast d.pos
  have h2pos : (0 : ℝ) < 2 * (d.val : ℝ) := by linarith
  have hfilt : Finset.univ.filter (fun y : Torus d L => torusDist b y = 1) =
      (Parisi.neighbors b).val := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hN b).2 y).symm
  have hvalid : (nbrForm d L a a' b).Valid n (R + 1) := by
    unfold Form.Valid
    intro t ht
    have ht' : t ∈ (Parisi.neighbors b).val.toList.map (nbrAtom d L a a') := ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht'
    have hyN : torusDist b y = 1 := ((hN b).2 y).1 (Finset.mem_toList.1 hy)
    refine ⟨fun σ => unit_u σ a a' y, atSites_u ha ha' y, ?_, ?_⟩
    · simp [nbrAtom, nbrForm]
    · intro x hx
      have hxy : x = y := Finset.mem_singleton.1 hx
      subst hxy
      exact radius_nbr htri hb hyN
  have hval : ∀ σ : ℕ → Spin (Torus d L),
      (nbrForm d L a a' b).value σ 0 = act (torusK d L) (fun x => Parisi.u σ a a' x) b := by
    intro σ
    simp only [Form.value, nbrForm, List.map_map, Finset.sum_map_toList, nbrAtom,
      Function.comp_apply, u_move, act]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : torusDist b y = 1 <;> simp [torusK, h, nbrAtom, u_move]
  have hmass : (nbrForm d L a a' b).mass = 1 := by
    have hc : ((Parisi.neighbors b).val.card : ℝ) = 2 * (d.val : ℝ) := by
      rw [(hN b).1]
      norm_num
    simp only [Form.mass, nbrForm, List.map_map, Finset.sum_map_toList, nbrAtom,
      Function.comp_def]
    rw [Finset.sum_const, nsmul_eq_mul, hc, abs_of_pos (inv_pos.2 h2pos),
      mul_inv_cancel₀ h2pos.ne']
  refine ⟨nbrForm d L a a' b, hvalid, ?_, hmass.le, fun σ => hval σ⟩
  simp [nbrForm]

end Parisi.ComparisonRecursion.Proofs
