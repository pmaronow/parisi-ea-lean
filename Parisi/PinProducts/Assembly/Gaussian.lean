module
public import Parisi.PinProducts.Statements.Gaussian
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts

theorem PPGExpPair_of_test (hG : GaussianStatement) (ht : PPGExpTestStatement) :
    PPGExpPairStatement := by
  intro r
  obtain ⟨hc, hb, hd, hi, hm⟩ := ht r
  obtain ⟨hz, _, he⟩ := hG.1 _ hc hb
  rw [hd, integral_const_mul, hm] at he
  exact ⟨hi, hm, hz, he⟩

theorem PPGPowerMoment_of_test (hG : GaussianStatement) (ht : PPGPowerTestStatement) :
    PPGPowerMomentStatement := by
  intro n
  obtain ⟨hc, hb, hd⟩ := ht n
  obtain ⟨hi, _, he⟩ := hG.1 _ hc hb
  rw [hd, integral_const_mul] at he
  simpa only [pow_succ'] using And.intro hi he

theorem PPGFourthFactor_of_moments (hm : PPGPowerMomentStatement)
    (he : PPGExpandFourthStatement) (hs : PPGSlopeBoundStatement)
    (hp : PPGPolynomialBoundStatement) : PPGFourthFactorStatement := by
  intro p
  obtain ⟨K, hK, hpoly⟩ := hp p.t p.ht
  refine ⟨K, hK, ?_⟩
  intro d w
  obtain ⟨ha, hb⟩ := hs p d w
  obtain ⟨hi, hv⟩ := he hm (PP.intercept w)
    (PP.scaled (PP.v p d) w / PP.v p d * Real.sqrt (PP.v p d))
  simpa only [PP.factor, mul_assoc] using And.intro hi (hv.le.trans (hpoly d _ _ ha hb))

theorem PPGTiltProduct_of_factors (hp : PPGExpPairStatement) (hf : PPGTiltFactorStatement)
    (hiid : PPGIidStatement) : PPGTiltProductStatement := by
  intro p d I _ w a
  let f := fun (i : I) (x : ℝ) =>
    PP.factor p d (w i) x * Real.exp (a i * (Real.sqrt (PP.v p d) * x))
  have h := hiid I f (fun i => PP.response p d (w i) (a i))
    (fun i => hf hp p d (w i) (a i))
  simpa only [f, PP.weight, PP.tilt, Finset.prod_mul_distrib] using h

theorem PPGFourthProduct_of_factors (hf : PPGFourthFactorStatement)
    (hc : PPGCountFactorsStatement) (hr : PPGFourthRootStatement)
    (hiid : PPGIidStatement) : PPGFourthProductStatement := by
  intro p
  obtain ⟨K, hK, hfactor⟩ := hf p
  obtain ⟨C, hC, hroot⟩ := hr K hK
  refine ⟨C, hC, ?_⟩
  intro d hd I _ w
  obtain ⟨h0, hle⟩ := hc p d (K * (d.val : ℝ) ^ 2) (hfactor d) I w
  have hbound := hroot d hd (PP.cost w) _ h0 hle
  obtain ⟨hi, he⟩ := hiid I (fun i x => PP.factor p d (w i) x ^ 4)
    (fun i => ∫ x, PP.factor p d (w i) x ^ 4 ∂standard)
    (fun i => ⟨(hfactor d (w i)).1, rfl⟩)
  rw [← he] at hbound
  simpa only [PP.weight, Finset.prod_pow] using And.intro hi hbound

theorem PPGProduct_of_leaves (hG : GaussianStatement)
    (he : PPGExpTestStatement) (ht : PPGTiltFactorStatement)
    (hp : PPGPowerTestStatement) (hx : PPGExpandFourthStatement)
    (hs : PPGSlopeBoundStatement) (hb : PPGPolynomialBoundStatement)
    (hc : PPGCountFactorsStatement) (hr : PPGFourthRootStatement)
    (hiid : PPGIidStatement) : PPGProductStatement := by
  have htilt := PPGTiltProduct_of_factors (PPGExpPair_of_test hG he) ht hiid
  have hf := PPGFourthFactor_of_moments (PPGPowerMoment_of_test hG hp) hx hs hb
  intro p
  obtain ⟨C, hC, hfour⟩ := PPGFourthProduct_of_factors hf hc hr hiid p
  refine ⟨C, hC, ?_⟩
  intro d hd I _ w
  obtain ⟨hi, hbound⟩ := hfour d hd I w
  refine ⟨?_, hi, hbound, htilt p d I w⟩
  unfold PP.weight PP.factor
  fun_prop

end Parisi
