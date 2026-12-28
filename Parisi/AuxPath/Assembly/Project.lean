module
public import Parisi.AuxPath.Statements.Project

@[expose] public section
open MeasureTheory
namespace Parisi
open Spatial Local Contracts

theorem auxPathProjGauged_of_actions
    (hs : auxPathProjSignedStatement) (hlaw : auxPathProjGaugeLawStatement)
    (ha : auxPathProjGaugeActionStatement) (hlog : auxPathProjLogStatement)
    (hG : GaussianStatement) (hGauge : GaugeStatement)
    (p : Parameters) (d : Dim) (L : Side) : auxPathProjGauged p d L := by
  intro σ
  have hsign : ∀ y, sign (σ y) ^ 2 = 1 := by
    intro y
    cases σ y <;> simp [sign]
  have hv : auxPathProjPreserves (signedVec σ) := hs hG _ (fun y => sign (σ y)) hsign
  obtain ⟨g, hg, hact⟩ := ha d L σ hv
  refine ⟨hlaw hGauge d L σ (hs hG (Fin (depth d) × Torus d L)
    (fun i => sign (σ i.2)) (fun i => hsign i.2)), ?_⟩
  intro z
  rw [← hg]
  exact hlog d L _ _ _ hact p z σ

theorem auxPathProjTranslated_of_actions
    (hp : auxPathProjPermStatement) (he : auxPathProjEdgesStatement)
    (ha : auxPathProjShiftActionStatement) (hlog : auxPathProjLogStatement)
    (hGeo : GeometryStatement) (p : Parameters) (d : Dim) (L : Side) :
    auxPathProjTranslated p d L := by
  intro a
  obtain ⟨π, hπ⟩ := he hGeo d L a
  have hv : auxPathProjPreserves (auxPathProjShift a) := hp _ (Equiv.addRight a)
  obtain ⟨e, g, hg, hact, hpath⟩ := ha d L a hv π hπ
  refine ⟨_, hp _ e, ?_, hpath⟩
  intro z
  have h := hlog d L _ _ _ hact p z (allPlus _)
  rw [hg] at h
  exact h

theorem auxPathProj_of_steps
    (hs : auxPathProjSignedStatement) (hp : auxPathProjPermStatement)
    (hlaw : auxPathProjGaugeLawStatement) (hga : auxPathProjGaugeActionStatement)
    (he : auxPathProjEdgesStatement) (hsa : auxPathProjShiftActionStatement)
    (hlog : auxPathProjLogStatement) (hn : auxPathProjNormalizeStatement)
    (ht : auxPathProjTiltStatement) (hprod : auxPathProjProductStatement)
    (hd : auxPathProjDensityStatement) (hc : auxPathProjCurvatureStatement)
    (hv : auxPathProjVolumeStatement) (hl : auxPathProjLinearStatement)
    (hm : auxPathProjMeanStatement) (hz : auxPathProjCenterStatement)
    (hx : auxPathProjExpandStatement) (hb : auxPathProjBlocksStatement)
    (hr : auxPathProjRowStatement) (hsum : auxPathProjSumStatement)
    (hret : auxPathProjReturnStatement) : auxPathProjConclusionStatement := by
  intro hG hGauge hBL hGeo p d L hsp hpot hmass
  have hg := auxPathProjGauged_of_actions hs hlaw hga hlog hG hGauge p d L
  have hsh := auxPathProjTranslated_of_actions hp he hsa hlog hGeo p d L
  have hu := hpot (allPlus _)
  obtain ⟨hw, hi, hw1⟩ := hn p d L hg hu.1 (fun σ => (hpot σ).2.2) hmass
  obtain ⟨Q, hQ, hweighted⟩ := ht p d L hw hi hw1
  obtain ⟨C, hC, hμ⟩ := hd (Inputs d L) (hprod _)
  have hstrong : strongLaw 1 Q :=
    ⟨_, hu.1, hc _ _ hu.1 hu.2.1, hv p d L Q hw hQ C hC hμ⟩
  obtain ⟨hint, hvar⟩ := hl hBL _ Q hstrong
  have hzero := hz d L Q hsp hint (hm p d L Q hweighted hsh hint)
  intro k hk
  have hrow (x : Torus d L) :
      Integrable (fun z => (projectedDifference k z (allPlus _) x) ^ 2) Q.toMeasure ∧
      varOf Q (fun z => projectedDifference k z (allPlus _) x) ≤ 2 * rho d L := by
    have h := hvar (auxPathProjCoeff k x)
    rw [← hx d L k x, hb d L k hk x] at h
    exact ⟨h.1, h.2.trans (hr d L hsp k x)⟩
  obtain ⟨hsize, hbound⟩ := hsum d L Q k (hzero k) hrow
  exact (hret p d L Q hg hweighted k hsize).trans_le hbound

end Parisi
