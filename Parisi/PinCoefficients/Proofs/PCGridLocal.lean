module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open Parisi

private lemma site_mem_gridSites {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {x : Torus d L} (hx : x ∈ B) : x ∈ PC.gridSites B := by
  unfold PC.gridSites
  exact Finset.mem_union_left _ hx

private lemma inl_mem_gridSupport {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {x : Torus d L} (hx : x ∈ PC.gridSites B) :
    (Sum.inl x : Features (Torus d L)) ∈ PC.gridSupport B := by
  unfold PC.gridSupport
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)

private lemma incident_mem_gridSupport {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {c : Features (Torus d L)} (hc : c ∈ Spatial.incident B) : c ∈ PC.gridSupport B := by
  unfold PC.gridSupport
  exact Finset.mem_union_left _ hc

private lemma scaleAt_eq_zero {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (y : B → ℝ) (c : Features (Torus d L)) (hc : c ∉ PC.gridSupport B) :
    PC.scaleAt p B y c = 0 := by
  cases c with
  | inl x =>
    by_cases hx : x ∈ B
    · exact absurd (inl_mem_gridSupport (site_mem_gridSites hx)) hc
    · simp [PC.scaleAt, hx]
  | inr e => rfl

private lemma density_congr {d : Dim} {L : Side} {B : Finset (Torus d L)}
    (a z w : Noise (Torus d L))
    (ha : ∀ c, c ∉ PC.gridSupport B → a c = 0)
    (hzw : ∀ c ∈ PC.gridSupport B, z c = w c) :
    PC.density a z = PC.density a w := by
  unfold PC.density
  have hs : (∑ c, a c * z c) = ∑ c, a c * w c := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c ∈ PC.gridSupport B
    · rw [hzw c hc]
    · rw [ha c hc, zero_mul, zero_mul]
  rw [hs]

private lemma likelihood_congr {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (hin : PC.gridInactive p B) (z w : Noise (Torus d L))
    (hzw : ∀ c ∈ PC.gridSupport B, z c = w c) :
    Spatial.likelihood p B z = Spatial.likelihood p B w := by
  unfold Spatial.likelihood
  apply Finset.prod_congr rfl
  intro y hy
  by_cases hs : y ∈ PC.gridSites B
  · have hz : z (Sum.inl y) = w (Sum.inl y) := hzw _ (inl_mem_gridSupport hs)
    have ht : Spatial.tiltField p B y z = Spatial.tiltField p B y w := by
      unfold Spatial.tiltField
      apply Finset.sum_congr rfl
      intro e _
      split_ifs with h'
      · rw [hzw _ (incident_mem_gridSupport h'.1)]
      · rfl
    dsimp only
    rw [hz, ht]
  · unfold PC.gridInactive at hin
    obtain ⟨hv, hf⟩ := hin y hs
    dsimp only
    simp [hv, hf, p.hγ.ne']

private lemma gridWeight_congr {d : Dim} {L : Side} (p : Parameters) (B : Finset (Torus d L))
    (hin : PC.gridInactive p B) (W : Noise (Torus d L) → ℝ)
    (hW : Spatial.incidentWeight B W) (y : B → ℝ) (z w : Noise (Torus d L))
    (hzw : ∀ c ∈ PC.gridSupport B, z c = w c) :
    PC.gridWeight p B W y z = PC.gridWeight p B W y w := by
  unfold Spatial.incidentWeight at hW
  have hWz : W z = W w := hW.2 z w (fun c hc => hzw c (incident_mem_gridSupport hc))
  unfold PC.gridWeight
  rw [density_congr (PC.scaleAt p B y) z w (fun c hc => scaleAt_eq_zero p B y c hc) hzw,
    likelihood_congr p B hin z w hzw, hWz]

public theorem PCGridLocal : Parisi.PCGridLocalStatement := by
  intro p d L B hin F W y hW
  unfold Spatial.ByNoise
  intro z w hzw
  have h := gridWeight_congr p B hin W hW y z w hzw
  funext σ
  simp only [PC.gridTest]
  rw [h]

end Parisi.PinCoefficients.Proofs
