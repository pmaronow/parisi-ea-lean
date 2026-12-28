module
public import Parisi.Permutations.Statements.Trace

namespace Parisi.Permutations.Proofs

open Parisi

private lemma endpoint_erase_sum {V : Type} [Fintype V] [DecidableEq V] (f : V → ℝ) (x y : V)
    (hxy : x ≠ y) :
    ∑ j ∈ (Finset.univ.erase x).erase y, f j = ∑ j, f j - f x - f y := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have h1 := Finset.sum_erase_add (Finset.univ.erase x) f hy
  have h2 := Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)
  linarith

private lemma endpoint_cross_sum {V : Type} [Fintype V] (K Q : Profile V) (x y : V) :
    ∑ j, (K x j - K y j) * (Q x j - Q y j) =
      permCross K Q x x - permCross K Q x y - permCross K Q y x + permCross K Q y y := by
  have h : ∀ j, (K x j - K y j) * (Q x j - Q y j) =
      K x j * Q x j - K x j * Q y j - K y j * Q x j + K y j * Q y j := fun j => by ring
  unfold permCross
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma endpoint_ne {V : Type} [Fintype V] [DecidableEq V] (K Q : Profile V)
    (hKs : ∀ i j, K i j = K j i) (hKd : ∀ i, K i i = 0)
    (hQs : ∀ i j, Q i j = Q j i) (hQd : ∀ i, Q i i = 1) (x y : V) (hxy : x ≠ y) :
    ∑ j ∈ (Finset.univ.erase x).erase y, (K x j - K y j) * (Q x j - Q y j) =
      permCross K Q x x + permCross K Q y y - permCross K Q x y - permCross K Q y x +
        2 * K x y * (1 - Q x y) := by
  have hs : ∑ j ∈ (Finset.univ.erase x).erase y, (K x j - K y j) * (Q x j - Q y j) =
      ∑ j, (K x j - K y j) * (Q x j - Q y j) - (K x x - K y x) * (Q x x - Q y x)
        - (K x y - K y y) * (Q x y - Q y y) :=
    endpoint_erase_sum (fun j => (K x j - K y j) * (Q x j - Q y j)) x y hxy
  have hgx : (K x x - K y x) * (Q x x - Q y x) = -(K x y * (1 - Q x y)) := by
    rw [hKd x, hQd x, hKs y x, hQs y x]
    ring
  have hgy : (K x y - K y y) * (Q x y - Q y y) = -(K x y * (1 - Q x y)) := by
    rw [hKd y, hQd y]
    ring
  rw [hs, hgx, hgy, endpoint_cross_sum K Q x y]
  ring

public theorem PermEndpoint : Parisi.PermEndpointStatement := by
  unfold Parisi.PermEndpointStatement
  intro p V _ _ K hK hQs hQd x y
  obtain ⟨hKs, _, hKd⟩ := hK
  unfold Parisi.Local.transposition
  by_cases hxy : x = y
  · subst hxy
    have h0 : ∑ j ∈ (Finset.univ.erase x).erase x,
        (K x j - K x j) * (Parisi.Local.pairQ p K x j - Parisi.Local.pairQ p K x j) = 0 :=
      Finset.sum_eq_zero fun j _ => by ring
    rw [h0, hKd x, hQd x]
    ring
  · exact endpoint_ne K (Parisi.Local.pairQ p K) hKs hKd hQs hQd x y hxy

end Parisi.Permutations.Proofs
