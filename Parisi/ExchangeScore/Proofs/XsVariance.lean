module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

open Parisi

private theorem edgeEntry_nonneg {V : Type} (K : Profile V) (hK : ∀ x y, 0 ≤ K x y)
    (e : Edge V) : 0 ≤ edgeEntry K e := by
  obtain ⟨q, hq⟩ := e
  induction q using Sym2.inductionOn
  next i j =>
    show 0 ≤ (K i j + K j i) / 2
    have h1 := hK i j
    have h2 := hK j i
    linarith

private theorem xsVar_nonneg {d : Dim} {L : Side} (p : Parameters) (K : Profile (Torus d L))
    (hK : ∀ x y, 0 ≤ K x y) (j : Features (Torus d L)) :
    0 ≤ xsVar p K j := by
  cases j with
  | inl i => exact p.hγ.le
  | inr e => exact mul_nonneg p.ht.le (edgeEntry_nonneg K hK e)

private theorem swapped_one_nonneg {d : Dim} {L : Side} (x s : Torus d L)
    (hK : ∀ a b, 0 ≤ torusK d L a b) :
    ∀ z w, 0 ≤ Parisi.Spatial.swappedProfile x s 1 z w := by
  intro z w
  show 0 ≤ (1 - 1) * torusK d L z w + 1 * torusK d L (Equiv.swap x (x + s) z) (Equiv.swap x (x + s) w)
  rw [sub_self, zero_mul, zero_add, one_mul]
  exact hK _ _

public theorem XsVariance : Parisi.XsVarianceStatement := by
  intro d L hv p x s
  have hK : ∀ a b, 0 ≤ torusK d L a b := hv.2.1
  exact ⟨fun j => xsVar_nonneg p (torusK d L) hK j,
    fun j => xsVar_nonneg p (Parisi.Spatial.swappedProfile x s 1) (swapped_one_nonneg x s hK) j⟩

end Parisi.ExchangeScore.Proofs
