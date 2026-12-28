module
public import Parisi.AuxPath.Statements.IPKernel

namespace Parisi.AuxPath.Proofs

open MeasureTheory Filter Topology
open Parisi.AuxPath.IP

public theorem auxPathIPOuter : Parisi.auxPathIPOuterStatement := by
  unfold Parisi.auxPathIPOuterStatement
  intro hMeas hTest hFiber hLip d L Ω A _ _ P k z hm H s F hF hreg hint
  obtain ⟨hP, hk, hkm, hzm, -⟩ := hm
  obtain ⟨hbM, -, hsM, -, -, hshM⟩ := hTest d L H s F hF
  unfold regular at hreg

  have hzero : ∀ w, shifted H s F 0 w = base H s w := by
    intro w
    simp [shifted, base]
  have hlogzero : ∀ p, logMass k z (shifted H s F 0) p = logMass k z (base H s) p := by
    intro p
    simp only [logMass, hzero]

  have hMI := hMeas d L Ω A k z hk hkm hzm
  have hzp : ∀ p, Measurable (z p) := fun p => Measurable.of_uncurry_left hzm
  have hresp_meas : Measurable (response k z H s F) := by
    have hnum := hMI (signedSum H s F) hsM
    have hden := hMI (base H s) hbM
    exact hnum.div hden
  have hlog_meas : ∀ t, Measurable (logMass k z (shifted H s F t)) := by
    intro t
    show Measurable (fun p => Real.log (∫ a, shifted H s F t (z p a) ∂k p))
    exact (hMI (shifted H s F t) (hshM t)).log

  have hfib : ∀ᵐ p ∂P, (∀ t, Integrable (fun a => shifted H s F t (z p a)) (k p) ∧
      0 < ∫ a, shifted H s F t (z p a) ∂k p) ∧
      HasDerivAt (fun t => ∫ a, shifted H s F t (z p a) ∂k p)
        (∫ a, signedSum H s F (z p a) ∂k p) 0 := by
    filter_upwards [hreg] with p hp
    have := hk p
    exact hFiber d L A (k p) (z p) (hzp p) H s F hF hp.1 hp.2
  have hlip : ∀ᵐ p ∂P, LipschitzWith 1
      (fun t => Real.log (∫ a, shifted H s F t (z p a) ∂k p)) := by
    filter_upwards [hfib] with p hp
    have := hk p
    exact hLip d L A (k p) (z p) (hzp p) H s F hF hp.1

  have hderiv : ∀ᵐ p ∂P, HasDerivAt (fun t => logMass k z (shifted H s F t) p)
      (response k z H s F p) 0 := by
    filter_upwards [hfib] with p hp
    have h1 := hp.2.log (hp.1 0).2.ne'
    have hresp_eq : response k z H s F p =
        (∫ a, signedSum H s F (z p a) ∂k p) / (∫ a, shifted H s F 0 (z p a) ∂k p) := by
      simp only [response, hzero]
    rw [hresp_eq]
    exact h1

  have hn : Real.nnabs (1 : ℝ) = 1 := by
    ext
    simp
  have hmain := hasDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ) (x₀ := (0 : ℝ))
    (bound := fun _ => (1 : ℝ)) (μ := P)
    (F := fun t p => logMass k z (shifted H s F t) p)
    (F' := response k z H s F) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hlog_meas t).aestronglyMeasurable)
    (by
      apply hint.congr
      exact Filter.Eventually.of_forall fun p => (hlogzero p).symm)
    hresp_meas.aestronglyMeasurable
    (by
      filter_upwards [hlip] with p hp
      show LipschitzOnWith (Real.nnabs 1)
        (fun t => Real.log (∫ a, shifted H s F t (z p a) ∂k p)) Set.univ
      rw [hn]
      exact hp.lipschitzOnWith)
    (integrable_const (1 : ℝ))
    (by
      filter_upwards [hderiv] with p hp
      exact hp)
  refine ⟨fun t => ?_, hmain.2⟩
  refine Integrable.mono' ((hint.abs).add (integrable_const |t|))
    (hlog_meas t).aestronglyMeasurable ?_
  filter_upwards [hlip] with p hp
  have hd := hp.dist_le_mul t 0
  simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at hd
  have hB : logMass k z (base H s) p
      = Real.log (∫ a, shifted H s F 0 (z p a) ∂k p) := by
    simp only [logMass, hzero]
  have h2 := abs_sub_abs_le_abs_sub
    (Real.log (∫ a, shifted H s F t (z p a) ∂k p))
    (Real.log (∫ a, shifted H s F 0 (z p a) ∂k p))
  have hA : logMass k z (shifted H s F t) p
      = Real.log (∫ a, shifted H s F t (z p a) ∂k p) := rfl
  show ‖logMass k z (shifted H s F t) p‖ ≤ |logMass k z (base H s) p| + |t|
  rw [Real.norm_eq_abs, hA, hB]
  linarith [h2, hd]

end Parisi.AuxPath.Proofs
