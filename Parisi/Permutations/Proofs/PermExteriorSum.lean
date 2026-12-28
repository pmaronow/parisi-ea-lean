module
public import Parisi.Permutations.Statements.Swap

namespace Parisi.Permutations.Proofs

private theorem mem_erase_erase_iff {V : Type} [DecidableEq V] [Fintype V]
    {x y j : V} : j ∈ (Finset.univ.erase x).erase y ↔ j ≠ x ∧ j ≠ y := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

private theorem sum_split_two {V : Type} [DecidableEq V] [Fintype V]
    (f : V → ℝ) (x y : V) (hxy : x ≠ y) :
    ∑ i, f i = ∑ i ∈ (Finset.univ.erase x).erase y, f i + f y + f x := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have h1 := Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)
  have h2 := Finset.sum_erase_add (Finset.univ.erase x) f hy
  linarith

public theorem PermExteriorSum : Parisi.PermExteriorSumStatement := by
  intro V _ _ G x y hxy hsymm hxx hyy hxy0 hz
  have hyx0 : G y x = 0 := (hsymm y x).trans hxy0

  have hrowS : ∀ i ∈ (Finset.univ.erase x).erase y,
      ∑ j, G i j = G i y + G i x := by
    intro i hi
    have hi' := mem_erase_erase_iff.mp hi
    have hz0 : ∑ j ∈ (Finset.univ.erase x).erase y, G i j = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        obtain ⟨hjx, hjy⟩ := mem_erase_erase_iff.mp hj
        exact hz i j hi'.1 hi'.2 hjx hjy)
    have := sum_split_two (G i) x y hxy
    linarith

  have hrowx : ∑ j, G x j = ∑ j ∈ (Finset.univ.erase x).erase y, G x j := by
    have := sum_split_two (G x) x y hxy
    linarith
  have hrowy : ∑ j, G y j = ∑ j ∈ (Finset.univ.erase x).erase y, G y j := by
    have := sum_split_two (G y) x y hxy
    linarith

  have hA : ∑ i ∈ (Finset.univ.erase x).erase y, ∑ j, G i j
      = ∑ j ∈ (Finset.univ.erase x).erase y, (G x j + G y j) := by
    refine (Finset.sum_congr rfl hrowS).trans ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    linarith [hsymm i y, hsymm i x]
  have hD : ∑ j ∈ (Finset.univ.erase x).erase y, (G x j + G y j)
      = ∑ j ∈ (Finset.univ.erase x).erase y, G x j
        + ∑ j ∈ (Finset.univ.erase x).erase y, G y j :=
    Finset.sum_add_distrib
  have key : ∑ i, ∑ j, G i j
      = ∑ i ∈ (Finset.univ.erase x).erase y, ∑ j, G i j
        + ∑ j, G y j + ∑ j, G x j :=
    sum_split_two (fun i => ∑ j, G i j) x y hxy
  linarith [key, hA, hD, hrowx, hrowy]

end Parisi.Permutations.Proofs
