module
public import Parisi.AuxPath.Statements.Tilt

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath

private theorem logMean_hasDerivAt {A : Type} [MeasurableSpace A] (μ : Law A) (m : ℝ)
    (f : ℝ → A → ℝ) (k : A → ℝ) (t : ℝ) (hm : 0 < m) (hn : normalized μ m (f t))
    (hd : HasDerivAt (fun u => mass μ m (f u)) (m * numerator μ m (f t) k) t) :
    HasDerivAt (fun u => logMean μ m (f u)) (tilt μ m (f t) k) t := by
  have hM : 0 < mass μ m (f t) := hn.1
  have hT : tilt μ m (f t) k = numerator μ m (f t) k / mass μ m (f t) := hn.2.2.2 k
  have hm0 : m ≠ 0 := hm.ne'
  have hl := (hd.log hM.ne').div_const m
  rw [hT]
  unfold logMean
  convert hl using 1
  rw [div_right_comm, mul_div_cancel_left₀ _ hm0]

private theorem tilt_rate_hasDerivAt {A : Type} [MeasurableSpace A] (μ : Law A) (m : ℝ)
    (f g h : ℝ → A → ℝ) (t : ℝ) (hn : ∀ u, normalized μ m (f u))
    (hder : derivatives μ m f g h) :
    HasDerivAt (fun u => tilt μ m (f u) (g u)) (rate μ m (f t) (g t) (h t)) t := by
  have hfun : (fun u => tilt μ m (f u) (g u)) =
      fun u => numerator μ m (f u) (g u) / mass μ m (f u) :=
    funext fun u => (hn u).2.2.2 (g u)
  have hT : ∀ X : A → ℝ, tilt μ m (f t) X = numerator μ m (f t) X / mass μ m (f t) :=
    fun X => (hn t).2.2.2 X
  have hM : mass μ m (f t) ≠ 0 := (hn t).1.ne'
  have hd := (hder t).2.div (hder t).1 hM
  rw [hfun]
  convert hd using 1
  simp only [rate, hT]
  field_simp
  ring

public theorem auxPathQuotient : Parisi.auxPathQuotientStatement := by
  unfold Parisi.auxPathQuotientStatement
  intro A inst μ m f g h hm hn hder t
  exact ⟨logMean_hasDerivAt μ m f (g t) t hm (hn t) (hder t).1,
    tilt_rate_hasDerivAt μ m f g h t hn hder⟩

end Parisi.AuxPath.Proofs
