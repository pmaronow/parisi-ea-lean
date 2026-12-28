module
public import Parisi.SpectralMoments.Statements.Symmetry

public section
namespace Parisi
open Spatial Contracts

theorem smK_of_act (hm : SmActStatement) : SmKStatement := by
  intro d L U hu hd
  apply hm d L _ U hu
  intro x y
  unfold torusK
  rw [hd]

theorem smShift_of_act (hm : SmActStatement) (hk : SmKStatement) : SmShiftStatement := by
  intro hg d L hs s z v
  let U := Equiv.addRight z
  have hd := ((hg d).2.2 L).2.2.2.2.1
  have ht := hs.2.2.2.1.2.2.2.1
  have he (w : Vec d L) : diff s (w ∘ U) = diff s w ∘ U := by
    funext x
    change w (x + z) - w (x + s + z) = w (x + z) - w (x + z + s)
    rw [add_right_comm x s z]
  let r := act (torusK d L) v
  have hK := hk d L U U.bijective (fun x y => hd x y z) v
  have hP := hm d L (high d L) U U.bijective (fun x y => ht x y z) (diff s r)
  have hΔ := (congrArg (diff s) hK).trans (he r)
  have hfield := (congrArg (act (high d L)) hΔ).trans hP
  have h0 : U 0 = z := zero_add z
  exact (congrFun hfield 0).trans (congrArg (act (high d L) (diff s r)) h0)

theorem smOrigin_of_shift (hc : SmCovarianceStatement) (ht : SmShiftStatement) :
    SmOriginStatement := by
  intro hg p d L i hs ha
  let s := unit d L
  let F := fun (x : Torus d L) (v : Vec d L) =>
    act (high d L) (diff s (act (torusK d L) v)) x ^ 2
  have hz (z : Torus d L) : smEval p i (F z) = smEval p i (F 0) := by
    have hd := ((hg d).2.2 L).2.2.2.2.1
    refine Eq.trans ?_ (hc p d L i ha (Equiv.addRight z) (Equiv.addRight z).bijective
      (fun x y => hd x y z) (F 0))
    exact congrArg (smEval p i) (funext fun v =>
      congrArg (fun a : ℝ => a ^ 2) (ht hg d L hs s z v).symm)
  change smEval p i (F 0) = mean (fun z => smEval p i (F z))
  unfold mean
  simp only [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm

theorem smDensity_of_signed (hc : SmCovarianceStatement) (hk : SmKStatement)
    (hm : SmSignedMapStatement) (hf : SmFTChangeStatement) : SmDensityStatement := by
  intro hg p d L i ha hw
  constructor
  · intro π b k
    let U := permuteAxes (L := L) π b
    obtain ⟨hu, hp⟩ := hm d L π b
    have hd := ((hg d).2.2 L).2.2.2.2.2.1 π b
    refine Eq.trans ?_ (hc p d L i ha U hu hd (fun v => smMode v k))
    change smEval p i (fun v => smMode v (U k)) = _
    apply congrArg (smEval p i)
    funext v
    unfold smMode
    rw [hk d L U hu hd, hf d L U hu hp]
  · intro k
    obtain ⟨w, hn, _, he⟩ := hw
    change 0 ≤ expect p i ∅ (fun σ => smMode (u σ 0 1) k)
    rw [he 0 1 Nat.zero_ne_one (fun v => smMode v k)]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hn t) (sq_nonneg _)

end Parisi
