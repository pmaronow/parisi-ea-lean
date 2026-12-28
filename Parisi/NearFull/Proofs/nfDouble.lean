module
public import Parisi.NearFull.Statements.Cost

namespace Parisi.NearFull.Proofs

private theorem nfDouble_fibres {V : Type} [Fintype V] [DecidableEq V]
    (hcard : ∀ d : Parisi.Edge V,
      Fintype.card {x : Parisi.NFOrdered V // Parisi.nfForget x = d} = 2)
    (a : Parisi.Edge V → ℝ) :
    (∑ x : Parisi.NFOrdered V, a (Parisi.nfForget x)) = 2 * ∑ d, a d := by
  have hfib : (∑ x : Parisi.NFOrdered V, a (Parisi.nfForget x)) =
      ∑ d : Parisi.Edge V, ∑ x : {x : Parisi.NFOrdered V // Parisi.nfForget x = d},
        a (Parisi.nfForget x) :=
    (Fintype.sum_fiberwise (fun x : Parisi.NFOrdered V => Parisi.nfForget x)
      (fun x => a (Parisi.nfForget x))).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hc : (∑ x : {x : Parisi.NFOrdered V // Parisi.nfForget x = d},
      a (Parisi.nfForget x)) =
      ∑ _x : {x : Parisi.NFOrdered V // Parisi.nfForget x = d}, a d :=
    Finset.sum_congr rfl fun x _ => congrArg a x.2
  rw [hc, Finset.sum_const, Finset.card_univ, hcard d, nsmul_eq_mul]
  norm_num

private theorem nfDouble_split {V : Type} [Fintype V] [DecidableEq V]
    (b : V → V → ℝ) (hdiag : ∀ i, b i i = 0) :
    (∑ i, ∑ j, b i j) =
      ∑ x : Parisi.NFOrdered V, b x.val.1 x.val.2 := by
  have hprod : (∑ x : V × V, b x.1 x.2) = ∑ i, ∑ j, b i j :=
    Fintype.sum_prod_type' b
  have hsplit : (∑ x : V × V, b x.1 x.2) =
      (∑ x : Parisi.NFOrdered V, b x.val.1 x.val.2) +
        ∑ x : {x : V × V // ¬ (x.1 ≠ x.2)}, b x.val.1 x.val.2 :=
    (Fintype.sum_subtype_add_sum_subtype (fun x : V × V => x.1 ≠ x.2)
      (fun x : V × V => b x.1 x.2)).symm
  have hzero : (∑ x : {x : V × V // ¬ (x.1 ≠ x.2)}, b x.val.1 x.val.2) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hx : x.val.1 = x.val.2 := not_not.mp x.property
    rw [hx]
    exact hdiag x.val.2
  rw [← hprod, hsplit, hzero, add_zero]

public theorem nfDouble : Parisi.nfDoubleStatement := by
  intro V _ _ hcard a b hdiag hb
  have hmain : (∑ x : Parisi.NFOrdered V, b x.val.1 x.val.2) =
      ∑ x : Parisi.NFOrdered V, a (Parisi.nfForget x) :=
    Finset.sum_congr rfl fun x _ => hb x
  rw [nfDouble_split b hdiag, hmain]
  exact nfDouble_fibres hcard a

end Parisi.NearFull.Proofs
