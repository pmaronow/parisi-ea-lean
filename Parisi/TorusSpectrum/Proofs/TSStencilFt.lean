module
public import Parisi.TorusSpectrum.Statements.Fourier

namespace Parisi.TorusSpectrum.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private lemma ft_add_aux (g h : Torus d L → ℝ) (k : Torus d L) :
    ft (fun x => g x + h x) k = ft g k + ft h k := by
  unfold Parisi.Spatial.ft
  simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib, add_div]

private lemma ft_smul_aux (c : ℝ) (g : Torus d L → ℝ) (k : Torus d L) :
    ft (fun x => c * g x) k = (c : ℂ) * ft g k := by
  unfold Parisi.Spatial.ft
  simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

private lemma ft_sum_aux {ι : Type} [Fintype ι] (F : ι → Torus d L → ℝ) (k : Torus d L) :
    ft (fun x => ∑ i, F i x) k = ∑ i, ft (F i) k := by
  unfold Parisi.Spatial.ft
  simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_comm

public theorem TSStencilFt : Parisi.TSStencilFtStatement := by
  unfold Parisi.TSStencilFtStatement
  intro hS d L v k
  have hS' : ∀ (d : Dim) (L : Side) (v : Vec d L) (x : Torus d L),
      act (torusK d L) v x =
        (2 * (d.val : ℝ))⁻¹ * ∑ i : Axis d, (v (x + axis i) + v (x - axis i)) := hS
  have hact : act (torusK d L) v =
      fun x => (2 * (d.val : ℝ))⁻¹ * ∑ i : Axis d, (v (x + axis i) + v (x - axis i)) :=
    funext (hS' d L v)
  have hc : (((2 * (d.val : ℝ))⁻¹ : ℝ) : ℂ) = (2 * (d.val : ℂ))⁻¹ := by
    norm_num
  rw [hact]
  simp only [ft_smul_aux, ft_sum_aux, ft_add_aux, sub_eq_add_neg]
  rw [hc]

end Parisi.TorusSpectrum.Proofs
