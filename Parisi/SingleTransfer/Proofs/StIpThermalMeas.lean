module
public import Parisi.SingleTransfer.Statements.Interpolation

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Spatial Parisi.ST Parisi.ST.Ip

private lemma thermal_eq_ratio {d : Dim} {L : Side} (p : Parameters) (F : Data d L → ℝ)
    (s : ℝ) (e : Env d L) :
    thermal p F s e =
      (∫ q, Real.exp (baseEnergy p e q + s * leafScore e q) * F (readData e q) ∂base e) /
        ∫ q, Real.exp (baseEnergy p e q + s * leafScore e q) ∂base e := by
  unfold thermal stGibbs
  rw [integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]

private lemma measurable_integral_base {d : Dim} {L : Side}
    (hB : Measurable (base (d := d) (L := L)))
    (hfin : ∀ e : Env d L, base e Set.univ = Fintype.card (X d L))
    (G : (ℝ × Env d L) × Label d L → ℝ) (hG : Measurable G) :
    Measurable (fun x : ℝ × Env d L => ∫ q, G (x, q) ∂base x.2) := by
  let κ : Kernel (Env d L) (Label d L) := ⟨base, hB⟩
  have hκ : IsFiniteKernel κ :=
    ⟨⟨(Fintype.card (X d L) : ENNReal), ENNReal.natCast_lt_top _, fun e => (hfin e).le⟩⟩
  let κ' : Kernel (ℝ × Env d L) (Label d L) := κ.comap Prod.snd measurable_snd
  have hκ' : IsSFiniteKernel κ' := inferInstance
  have hS : StronglyMeasurable (fun x : ℝ × Env d L => ∫ q, G (x, q) ∂κ' x) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := κ') (f := G) hG.stronglyMeasurable
  exact hS.measurable

public theorem StIpThermalMeas : Parisi.StIpThermalMeasStatement := by
  unfold StIpThermalMeasStatement
  intro p d L hB hfin hR hBE hT F hF
  have hφ : Measurable (fun x : (ℝ × Env d L) × Label d L => (x.1.2, x.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hRx : Measurable (fun x : (ℝ × Env d L) × Label d L => readData x.1.2 x.2) :=
    hR.comp hφ
  have hLS : Measurable (fun x : (ℝ × Env d L) × Label d L => leafScore x.1.2 x.2) :=
    hT.comp hRx
  have hBx : Measurable (fun x : (ℝ × Env d L) × Label d L => baseEnergy p x.1.2 x.2) :=
    hBE.comp hφ
  have hFx : Measurable (fun x : (ℝ × Env d L) × Label d L => F (readData x.1.2 x.2)) :=
    hF.comp hRx
  have hW : Measurable (fun x : (ℝ × Env d L) × Label d L =>
      Real.exp (baseEnergy p x.1.2 x.2 + x.1.1 * leafScore x.1.2 x.2)) :=
    Real.continuous_exp.measurable.comp
      (hBx.add ((measurable_fst.comp measurable_fst).mul hLS))
  have hM : Measurable (fun x : ℝ × Env d L => ∫ q,
      Real.exp (baseEnergy p x.2 q + x.1 * leafScore x.2 q) * F (readData x.2 q) ∂base x.2) :=
    measurable_integral_base hB hfin
      (fun z => Real.exp (baseEnergy p z.1.2 z.2 + z.1.1 * leafScore z.1.2 z.2) * F (readData z.1.2 z.2))
      (hW.mul hFx)
  have hD : Measurable (fun x : ℝ × Env d L => ∫ q,
      Real.exp (baseEnergy p x.2 q + x.1 * leafScore x.2 q) ∂base x.2) :=
    measurable_integral_base hB hfin
      (fun z => Real.exp (baseEnergy p z.1.2 z.2 + z.1.1 * leafScore z.1.2 z.2)) hW
  convert hM.div hD using 1
  funext x
  exact thermal_eq_ratio p F x.1 x.2

end Parisi.SingleTransfer.Proofs
