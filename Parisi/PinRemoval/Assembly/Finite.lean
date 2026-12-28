module
public import Parisi.PinRemoval.Statements.Finite
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

public section
open MeasureTheory Set
namespace Parisi
open Local PinRemoval

theorem pinRemovalTest_of_joint (hj : pinRemovalJointStatement)
    (ha : pinRemovalAverageStatement) : pinRemovalTestStatement := by
  intro U _ p n f M hp hf
  exact ha _ _ f M (hj U p hp n) hf

theorem pinRemovalDerivs_of_axis (ha : pinRemovalAxisStatement)
    (hp : pinRemovalProductStatement) (hc : pinRemovalCenterStatement)
    (hb : pinRemovalBothStatement) (hd : pinRemovalDirectionsStatement) :
    pinRemovalDerivsStatement := by
  intro U I _ _ _ q D hz n f hsm x i
  let g : U → ℝ := fun u => D u i
  let J := fun y => testSum (lawAt q D y) (fun t => f t * slope (lawAt q D y) g t)
  let K := fun y => testSum (lawAt q D y) (fun t => f t * diagCoef (lawAt q D y) g t)
  refine hd I (response q D f) J K (Pi.single i 1) hsm ?_ x
  intro y
  let p : ℝ → U → ℝ := fun s => lawAt q D (y + s • Pi.single i 1)
  have he : p 0 = lawAt q D y := by simp [p]
  have h : ∀ u, HasDerivAt (fun s => p s u) (p 0 u * (g u - av (p 0) g)) 0 := by
    rw [he]
    exact ha U I q D hz y i
  have H := hb U p g n f (hp U p g h n) (hc U p g h)
  rw [he] at H
  exact H

theorem pinRemovalCombine_of_linear (hr : pinRemovalRankOneStatement)
    (hl : pinRemovalLinearityStatement) : pinRemovalCombineStatement := by
  intro U I _ _ p D r n t
  refine Eq.trans ?_ (hl U I p (fun i u v => D u i * D v i) r n t)
  exact Finset.sum_congr rfl fun i _ => congrArg (r i * ·) (hr U p (fun u => D u i) n t)

theorem pinRemovalTrace_of_combine (hc : pinRemovalCombineStatement)
    (hs : pinRemovalSumStatement) : pinRemovalTraceStatement := by
  intro U I _ _ _ p D n f H h r x
  refine Eq.trans ?_ (hs U I (p x) r n f
    (fun i t => diagCoef (p x) (fun u => D u i) t) _ (hc U I (p x) D r n))
  exact Finset.sum_congr rfl fun i _ => congrArg (r i * ·) (h x i).2

theorem pinRemovalBounded_of_coef (ha : pinRemovalAverageStatement)
    (ht : pinRemovalTestStatement) (hc : pinRemovalCoefStatement) :
    pinRemovalBoundedStatement := by
  intro U _ p C K hp hK hC n hn f M _ hf
  apply ht U p n _ _ hp
  intro t
  rw [abs_mul, mul_comm]
  exact mul_le_mul (hc U p C K (fun g => ha U p g K hp) hK hC n hn t)
    (hf t) (abs_nonneg _) ((abs_nonneg _).trans
      (hc U p C K (fun g => ha U p g K hp) hK hC n hn t))

theorem pinRemovalPath_of_derivs (hm : pinRemovalMassStatement)
    (hs : pinRemovalSmoothStatement) (hd : pinRemovalDerivsStatement)
    (he : pinRemovalDomStatement) (ht : pinRemovalTraceStatement)
    (hb : pinRemovalBoundedStatement) (hi : pinRemovalIntegralStatement)
    (hh : pinRemovalHalfStatement) : pinRemovalPathStatement := by
  intro heat U I _ _ _ q D v w K n f M hq hv hw hK hC hn hM hf s h
  have hz := hm U I q D hq
  have sm := hs U I q D (fun x => (hz x).1) n f
  have derivs := hd U I q D (fun x => (hz x).1) n f sm
  have dom := he U I (lawAt q D) D n f (fun x => (hz x).2) derivs
  obtain ⟨hval, hess, hpath⟩ := (heat I v w (response q D f) hv hw sm dom).2 s h
  obtain ⟨hint, heq⟩ := hi I v w (response q D f)
    (fun x => contraction (lawAt q D x) (gram (w-v) D) f) s hess
    (ht U I (lawAt q D) D n f (response q D f) derivs (w-v))
  rw [heq] at hpath
  refine ⟨hval, hint, hpath, hh I _ _ hint ?_⟩
  intro z
  exact (hb U _ _ K (hz (heatPoint v w s z)).2 hK hC n hn f M hM hf).trans_eq (by ring)

theorem pinRemovalFinite_of_path (h : pinRemovalPathStatement) : pinRemovalFiniteStatement := by
  intro heat U I _ _ _ q D v w K n f M hq hv hw hK hC hn hM hf
  have hp := h heat U I q D v w K n f M hq hv hw hK hC hn hM hf
  rw [← Real.norm_eq_abs]
  exact norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs => (hp s hs).2.2.1) fun s hs => by
      rw [Real.norm_eq_abs]
      exact (hp s (Ico_subset_Icc_self hs)).2.2.2

end Parisi
