module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

private theorem lin_shift_single {I : Type} [Fintype I] [DecidableEq I]
    (a x : I → ℝ) (i : I) (s : ℝ) :
    Parisi.Local.lin a (x + s • Pi.single i 1) = Parisi.Local.lin a x + s * a i := by
  unfold Parisi.Local.lin
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem rawMass_hasDerivAt {U I : Type} [Fintype U] [Fintype I] [DecidableEq I]
    (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) (i : I) (u : U) :
    HasDerivAt (fun s : ℝ => Parisi.PinRemoval.rawMass q D (x + s • Pi.single i 1) u)
      (Parisi.PinRemoval.rawMass q D x u * D u i) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => Parisi.Local.lin (D u) x + s * D u i) (D u i) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).mul_const (D u i)).const_add (Parisi.Local.lin (D u) x)
    exact h0.congr_deriv (by ring)
  have hf : (fun s : ℝ => Parisi.PinRemoval.rawMass q D (x + s • Pi.single i 1) u) =
      fun s : ℝ => q u * Real.exp (Parisi.Local.lin (D u) x + s * D u i) := by
    funext s
    unfold Parisi.PinRemoval.rawMass
    rw [lin_shift_single]
  rw [hf]
  refine ((h1.exp).const_mul (q u)).congr_deriv ?_
  simp only [Parisi.PinRemoval.rawMass, zero_mul, add_zero]
  ring

private theorem total_hasDerivAt {U I : Type} [Fintype U] [Fintype I] [DecidableEq I]
    (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) (i : I) :
    HasDerivAt (fun s : ℝ => ∑ v, Parisi.PinRemoval.rawMass q D (x + s • Pi.single i 1) v)
      (∑ v, Parisi.PinRemoval.rawMass q D x v * D v i) 0 :=
  HasDerivAt.fun_sum (fun v _ => rawMass_hasDerivAt q D x i v)

private theorem av_lawAt_eq {U I : Type} [Fintype U] [Fintype I] [DecidableEq I]
    (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) (i : I) :
    Parisi.PinRemoval.av (Parisi.PinRemoval.lawAt q D x) (fun v => D v i) =
      (∑ v, Parisi.PinRemoval.rawMass q D x v * D v i) / ∑ v, Parisi.PinRemoval.rawMass q D x v := by
  simp only [Parisi.PinRemoval.av, Parisi.PinRemoval.lawAt, Parisi.PinRemoval.normed]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem quotient_identity {U I : Type} [Fintype U] [Fintype I] [DecidableEq I]
    (q : U → ℝ) (D : U → I → ℝ) (x : I → ℝ) (i : I) (u : U)
    (hZ : (∑ v, Parisi.PinRemoval.rawMass q D x v) ≠ 0) :
    (Parisi.PinRemoval.rawMass q D x u * D u i * (∑ v, Parisi.PinRemoval.rawMass q D x v) -
        Parisi.PinRemoval.rawMass q D x u *
          (∑ v, Parisi.PinRemoval.rawMass q D x v * D v i)) /
      (∑ v, Parisi.PinRemoval.rawMass q D x v) ^ 2 =
    Parisi.PinRemoval.lawAt q D x u *
      (D u i - Parisi.PinRemoval.av (Parisi.PinRemoval.lawAt q D x) (fun v => D v i)) := by
  rw [av_lawAt_eq]
  simp only [Parisi.PinRemoval.lawAt, Parisi.PinRemoval.normed]
  field_simp

public theorem pinRemovalAxis : Parisi.pinRemovalAxisStatement := by
  intro U I _ _ _ q D hpos x i u
  have hZ : (∑ v, Parisi.PinRemoval.rawMass q D x v) ≠ 0 := (hpos x).ne'
  have hc := rawMass_hasDerivAt q D x i u
  have hd := total_hasDerivAt q D x i
  have hd0 : (∑ v, Parisi.PinRemoval.rawMass q D (x + (0 : ℝ) • Pi.single i 1) v) ≠ 0 := by
    simpa using hZ
  have hdiv := hc.div hd hd0
  show HasDerivAt (fun s : ℝ =>
      Parisi.PinRemoval.rawMass q D (x + s • Pi.single i 1) u /
        ∑ v, Parisi.PinRemoval.rawMass q D (x + s • Pi.single i 1) v) _ 0
  refine hdiv.congr_deriv ?_
  simp only [zero_smul, add_zero]
  exact quotient_identity q D x i u hZ

end Parisi.PinRemoval.Proofs
