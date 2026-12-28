module
public import Parisi.Factor.Statements.Field

namespace Parisi.Factor.Proofs

private lemma faBond_sub_noise {V : Type} [Fintype V] [DecidableEq V]
    (x y : Parisi.Noise V) (i j : V) :
    Parisi.faBond (x - y) i j = Parisi.faBond x i j - Parisi.faBond y i j := by
  unfold Parisi.faBond
  split_ifs
  · simp
  · simp

private lemma faY_sub_eq {V : Type} [Fintype V] [DecidableEq V]
    (p : Parisi.Parameters) (K : Parisi.Profile V) (x y : Parisi.Noise V) (i : V) :
    Parisi.faY p K x i - Parisi.faY p K y i =
      ∑ j, Real.sqrt (p.t * K i j) * Parisi.faBond (x - y) i j := by
  unfold Parisi.faY
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [faBond_sub_noise]
  ring

private lemma sum_sqrt_sq {V : Type} [Fintype V] [DecidableEq V]
    (p : Parisi.Parameters) (K : Parisi.Profile V) (hK : Parisi.ValidProfile K) (i : V) :
    ∑ j, Real.sqrt (p.t * K i j) ^ 2 = p.t * Parisi.Local.row K i := by
  unfold Parisi.Local.row
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.sq_sqrt (mul_nonneg p.ht.le (hK.2.1 i j))]

public theorem faRowEnergy : Parisi.faRowEnergyStatement := by
  unfold Parisi.faRowEnergyStatement
  intro V _ _ p K C i x y hK hrow
  rw [faY_sub_eq]
  have hcs :
      (∑ j, Real.sqrt (p.t * K i j) * Parisi.faBond (x - y) i j) ^ 2 ≤
        (∑ j, Real.sqrt (p.t * K i j) ^ 2) * (∑ j, Parisi.faBond (x - y) i j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hbound : ∑ j, Real.sqrt (p.t * K i j) ^ 2 ≤ p.t * C.val := by
    rw [sum_sqrt_sq p K hK i]
    exact mul_le_mul_of_nonneg_left hrow p.ht.le
  have hg : 0 ≤ ∑ j, Parisi.faBond (x - y) i j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  exact le_trans hcs (mul_le_mul_of_nonneg_right hbound hg)

end Parisi.Factor.Proofs
