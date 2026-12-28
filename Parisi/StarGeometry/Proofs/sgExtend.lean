module
public import Parisi.StarGeometry.Statements.Walsh

namespace Parisi.StarGeometry.Proofs

open Parisi

private lemma extend_mem {d : Dim} {L : Side} {m : ℕ} {W : Finset (Torus d L)}
    (x : Fin m → Parisi.Spin W) (i : ℕ) (hi : i < m) (z : Torus d L) (h : z ∈ W) :
    Parisi.sgExtend m W x i z = x ⟨i, hi⟩ ⟨z, h⟩ := by
  simp [Parisi.sgExtend, Parisi.Spatial.fill, hi, h]

private lemma restrict_extend {d : Dim} {L : Side} {m : ℕ} {W : Finset (Torus d L)}
    (x : Fin m → Parisi.Spin W) :
    Parisi.sgRestrict m W (Parisi.sgExtend m W x) = x := by
  funext j z
  show Parisi.sgExtend m W x j.val z.val = x j z
  exact extend_mem x j.val j.isLt z.val z.property

private lemma extend_restrict_apply {d : Dim} {L : Side} {m : ℕ} {W : Finset (Torus d L)}
    (σ : Parisi.Spatial.Config d L) (i : ℕ) (hi : i < m) (z : Torus d L) (hz : z ∈ W) :
    Parisi.sgExtend m W (Parisi.sgRestrict m W σ) i z = σ i z := by
  rw [extend_mem _ i hi z hz]
  rfl

private lemma first_of_atSites {d : Dim} {L : Side} {m : ℕ} {W : Finset (Torus d L)}
    {F : Parisi.Spatial.Test d L} (hF : Parisi.Spatial.AtSites m W F) :
    Parisi.Spatial.First m F := by
  unfold Parisi.Spatial.AtSites at hF
  unfold Parisi.Spatial.First
  intro σ τ hστ
  exact hF σ τ (fun i hi x _ => congrFun (hστ i hi) x)

private lemma atSites_extend_restrict {d : Dim} {L : Side} {m : ℕ} {W : Finset (Torus d L)}
    {F : Parisi.Spatial.Test d L} (hF : Parisi.Spatial.AtSites m W F)
    (σ : Parisi.Spatial.Config d L) :
    F (Parisi.sgExtend m W (Parisi.sgRestrict m W σ)) = F σ := by
  unfold Parisi.Spatial.AtSites at hF
  exact hF _ _ (fun i hi x hx => extend_restrict_apply σ i hi x hx)

public theorem sgExtend : Parisi.sgExtendStatement := by
  unfold Parisi.sgExtendStatement
  intro d L m W
  refine ⟨fun x => restrict_extend x, fun F hF => ⟨first_of_atSites hF, fun σ => atSites_extend_restrict hF σ⟩⟩

end Parisi.StarGeometry.Proofs
