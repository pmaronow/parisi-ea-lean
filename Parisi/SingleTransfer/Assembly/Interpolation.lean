module
public import Parisi.SingleTransfer.Statements.Interpolation

public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Parisi.ST Parisi.ST.Ip

theorem StIpFixed_of_leaves (hRef : StIpReferenceStatement)
    (hEnv : StIpEnvelopeStatement) (hNorm : StIpNormalizeStatement)
    (hDiff : StIpDifferentiateStatement) (hQuot : StIpQuotientStatement) :
    StIpFixedStatement := by
  intro p d L hAux f hf
  obtain ⟨C, hC⟩ := hf
  obtain ⟨hProb, hAE⟩ := hRef p hAux
  refine ⟨hProb, hAE.mono ?_⟩
  intro e he s hs
  have hd := hEnv (base e) (baseEnergy p e) (leafScore e) he
  have hr : regularAt p s e := hNorm (base e) (baseEnergy p e) (leafScore e) he hd s hs
  let : IsProbabilityMeasure (stGibbs p s e) := hr.2.1
  have hm : Measurable (obs f ∘ readData e) := measurable_of_countable _
  have hb : bounded (obs f ∘ readData e) := ⟨C, fun q => hC e.1 q.2⟩
  have hOne : bounded (fun _ : Label d L => (1 : ℝ)) := ⟨1, fun _ => abs_one.le⟩
  refine ⟨hr, MemLp.of_bound hm.aestronglyMeasurable C ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun q => (Real.norm_eq_abs _).le.trans (hC e.1 q.2)
  · have du := hDiff (base e) (baseEnergy p e) (leafScore e) he hd s hs
    exact hQuot (base e) (baseEnergy p e) (leafScore e) (obs f ∘ readData e) s
      he.1 hr.1 (du _ hm hb) (du (fun _ => 1) measurable_const hOne)

theorem StIpProjection_of_leaves (hRead : StIpReadStatement)
    (hBase : StIpBaseKernelStatement) (hMeas : StIpThermalMeasStatement)
    (hReal : StIpRealizationStatement) (hBound : StIpBoundStatement) :
    StIpProjectionStatement := by
  intro hPath p d L hp hProb hReg
  obtain ⟨hR, hH, hT⟩ := hRead p d L
  obtain ⟨hb, hfin⟩ := hBase d L
  have hm := hMeas p hb hfin hR hH hT
  refine ⟨hT, hm, fun s hs => ⟨fun σ => ((hp.1 s hs).2 σ).2.2, ?_⟩⟩
  intro F hF hB
  have hi := hBound p s hProb (hReg s hs) F hB (hm F hF).of_uncurry_left
  obtain ⟨C, hC⟩ := hB
  refine ⟨hi, (hReal p s (hReg s hs) F hF ⟨C, hC⟩ hi).trans ?_⟩
  exact hPath p hp s hs (fun w z σ => F (w, z, σ)) hF
    ⟨C, fun w z σ => hC (w, z, σ)⟩

theorem StIpMoment_of_leaves (hCap : StIpCapStatement) (hLim : StIpCapLimitStatement)
    (hFatou : StIpFatouStatement) : StIpMomentStatement := by
  intro p d L s hTransfer F A hF hAE hSpread
  obtain ⟨m, hi, hA⟩ := hSpread
  refine ⟨m, hFatou (ambient d L) (fun n => thermal p (cap F m n) s)
    (thermal p (fun x => (F x - m)^2) s) A ?_ (hCap p s hTransfer F m A hF hi hA) ?_⟩
  · intro n e
    exact integral_nonneg fun q => le_min (sq_nonneg _) (Nat.cast_nonneg n)
  · exact hAE.mono fun e he => hLim p s F m e he.1 he.2

theorem StIpScore_of_moment (hMoment : StIpMomentStatement)
    (hTherm : StIpThermalCSStatement) (hAnn : StIpAnnealedCSStatement) :
    StIpScoreStatement := by
  intro p d L s f A B hf hT hm hTrans hReg hS hField
  have hF : Measurable (obs f) := hf.comp (measurable_fst.prodMk measurable_snd.snd)
  have hD : Measurable (Function.uncurry (cov p f)) :=
    (hm _ (hF.mul hT)).sub ((hm _ hF).mul (hm _ hT))
  obtain ⟨a, ha⟩ := hMoment p s hTrans (obs f) A hF
    (hReg.mono fun _ he => ⟨he.1.2.1, he.2⟩) hS
  obtain ⟨b, hb⟩ := hMoment p s hTrans (terminal d L) B hT
    (hReg.mono fun _ he => ⟨he.1.2.1, he.1.2.2⟩) hField
  refine ⟨hD, hAnn (ambient d L) (cov p f s)
    (thermal p (fun x => (obs f x - a)^2) s)
    (thermal p (fun x => (terminal d L x - b)^2) s)
    A B hD.of_uncurry_left ?_ ?_ ha.1 ha.2 hb.1 hb.2 ?_⟩
  · exact fun _ => integral_nonneg fun _ => sq_nonneg _
  · exact fun _ => integral_nonneg fun _ => sq_nonneg _
  · refine hReg.mono fun e he => ?_
    let : IsProbabilityMeasure (stGibbs p s e) := he.1.2.1
    exact hTherm (stGibbs p s e) (obs f ∘ readData e) (leafScore e) a b he.2 he.1.2.2

theorem StInterpolation_of_ip (hFixed : StIpFixedStatement)
    (hProject : StIpProjectionStatement) (hScore : StIpScoreStatement)
    (hProduct : StIpProductStatement) (hFTC : StIpFTCStatement) :
    StInterpolationStatement := by
  intro hPath p d L hAux hp f A B hf hb _ _ hSpread
  obtain ⟨hProb, hAE⟩ := hFixed p hAux f hb
  let : IsProbabilityMeasure (ambient d L) := hProb
  obtain ⟨hT, hm, ht⟩ := hProject hPath p hp hProb
    (fun s hs => hAE.mono fun _ he => (he s hs).1)
  have hd := fun s hs => hScore p s f A B hf hT hm (ht s hs)
    (hAE.mono fun _ he => ⟨(he s hs).1, (he s hs).2.1⟩) (hSpread s hs).1 (hSpread s hs).2
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hInt, hC⟩ := hProduct (ambient d L) (cov p f) (Real.sqrt A * Real.sqrt B)
    (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))
    (hd 0 h0).1 (fun s hs => (hd s hs).2)
  have hF : Measurable (obs f) := hf.comp (measurable_fst.prodMk measurable_snd.snd)
  obtain ⟨K, hK⟩ := hb
  have hB : bounded (obs f) := ⟨K, fun x => hK x.1 x.2.2⟩
  have at0 := (ht 0 h0).2 (obs f) hF hB
  have at1 := (ht 1 h1).2 (obs f) hF hB
  change |pathMean p 1 (readPath (obs f)) - pathMean p 0 (readPath (obs f))| ≤ _
  rw [← at1.2, ← at0.2]
  exact (hFTC (ambient d L) (thermal p (obs f)) (cov p f) at0.1 at1.1
    (hAE.mono fun _ he s hs => (he s hs).2.2) hInt).trans hC

theorem StInterpolation_of_leaves (hRef : StIpReferenceStatement)
    (hEnv : StIpEnvelopeStatement) (hNorm : StIpNormalizeStatement)
    (hDiff : StIpDifferentiateStatement) (hQuot : StIpQuotientStatement)
    (hRead : StIpReadStatement) (hBase : StIpBaseKernelStatement)
    (hMeas : StIpThermalMeasStatement) (hReal : StIpRealizationStatement)
    (hBound : StIpBoundStatement) (hCap : StIpCapStatement) (hLim : StIpCapLimitStatement)
    (hFatou : StIpFatouStatement) (hTherm : StIpThermalCSStatement)
    (hAnn : StIpAnnealedCSStatement) (hProduct : StIpProductStatement) (hFTC : StIpFTCStatement) :
    StInterpolationStatement :=
  StInterpolation_of_ip (StIpFixed_of_leaves hRef hEnv hNorm hDiff hQuot)
    (StIpProjection_of_leaves hRead hBase hMeas hReal hBound)
    (StIpScore_of_moment (StIpMoment_of_leaves hCap hLim hFatou) hTherm hAnn) hProduct hFTC

end Parisi
