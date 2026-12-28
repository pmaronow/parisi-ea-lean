-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Volume.SpinGlassOrder.Errors
public import Parisi.Vendor.Spin.SpinGlassOrder.Gibbs
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation
public import Parisi.Vendor.Volume.SpinGlassOrder.Kernels

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def reduceDisplacements {d : ℕ} (n : ℕ) (D : Lattice d → ℝ) : Torus d n → ℝ :=
  fun u => ∑' z, if residue n z = u then D z else 0

structure LatticeKernelTransfer {d : ℕ} (K : Lattice d → ℝ) : Prop where
  squareMass : ∀ Ks, IsAdmissible K Ks →
    Tendsto (fun n => finiteSquaredMass (Ks n)) atTop (𝓝 (kernelSquareMass K))
  kernel : ∀ D : Lattice d → ℝ, IsKernel D → (Function.support D).Finite →
    ∀ᶠ n in atTop, IsKernel (reduceDisplacements n D)
  domination : ∀ Ks, IsAdmissible K Ks → ∀ (D : Lattice d → ℝ),
    IsKernel D → (Function.support D).Finite → ∀ τ > 0,
    (∀ z, τ * D z ≤ K z) →
    ∀ᶠ n in atTop, ∀ u, τ * reduceDisplacements n D u / 2 ≤ Ks n u

structure FiniteMomentTransfer {d : ℕ} (K : Lattice d → ℝ) (t γ : ℝ) : Prop where
  bond : ∀ Ks, IsAdmissible K Ks → ∀ j L, TorusSubsequenceConverges Ks t γ j L →
    ∀ (D : Lattice d → ℝ), (Function.support D).Finite →
    Tendsto (fun m => finiteKernelMoment (Ks (j m)) (reduceDisplacements (j m) D) t γ)
      atTop (𝓝 (∑' z, D z * fullCorrelation L z))
  field : ∀ Ks, IsAdmissible K Ks → ∀ j L, TorusSubsequenceConverges Ks t γ j L →
    Tendsto (fun m => finiteMeanOverlap (Ks (j m)) t γ) atTop (𝓝 (meanOverlap L))

def secantConstant (Cα : ℝ → ℝ) (t : ℝ) : ℝ :=
  Cα (1 / 3) * (3 * t / 2) ^ (1 - (1 / 3 : ℝ))

def scaleConstant (CI : ℝ → ℝ → ℝ → ℝ) (t A B₀ : ℝ) : ℝ :=
  4 * CI t (2 * A) (2 * B₀) / t

private theorem torus_card_ge_two {d : ℕ} (hd : 0 < d) (n : ℕ) :
    2 ≤ Fintype.card (Torus d n) := by
  rw [card_torus]
  cases d with
  | zero => omega
  | succ d =>
    rw [pow_succ]
    have hp : 0 < (n + 2) ^ d := by positivity
    nlinarith

private theorem finiteProbability_of_kernel {V : Type} [AddGroup V] [Fintype V]
    {D : V → ℝ} (hD : IsKernel D) : IsFiniteProbability D :=
  ⟨hD.1, by simpa only [tsum_fintype] using hD.2.2.2.2⟩

private theorem tendsto_third {b : ℕ → ℝ} {c : ℝ} (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n => b n ^ (1 / 3 : ℝ)) atTop (𝓝 (c ^ (1 / 3 : ℝ))) := by
  exact (Real.continuousAt_rpow_const c _ (Or.inr (by norm_num))).tendsto.comp hb

theorem criterionAnchors_of_torus {d : ℕ} {K : Lattice d → ℝ} {t γ : ℝ}
    {Cα : ℝ → ℝ} {μ : ℝ → ℝ → OrderParameter} (hd : 0 < d) (ht : 0 < t) (hγ : 0 ≤ γ)
    (hfinite : KernelMoments Cα μ) (hgrid : LatticeKernelTransfer K)
    (hconverges : FiniteMomentTransfer K t γ) {D : Lattice d → ℝ}
    (hD : IsKernel D) (hDs : (Function.support D).Finite) {τ : ℝ} (hτ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hdom : ∀ z, τ * D z ≤ K z)
    {L : JointLaw d} (hL : IsPeriodicLimit K t γ L) :
    (∀ h : ℝ, 0 < h → h ≤ t * τ / 2 →
      |(∑' z, D z * fullCorrelation L z) - overlapMoment (μ t γ) 2| ≤
        bondSecantError t (secantConstant Cα t) (kernelSquareMass K) h) ∧
    (0 < γ → ∀ h : ℝ, 0 < h → h ≤ γ / 2 →
      |meanOverlap L - overlapMoment (μ t γ) 1| ≤
        fieldSecantError γ (secantConstant Cα t) (kernelSquareMass K) h) := by
  obtain ⟨Ks, hKs, j, hj, hjlim⟩ := hL
  have hsub : TorusSubsequenceConverges Ks t γ j L := ⟨hj, hjlim⟩
  have hje := hj.tendsto_atTop
  have hb := tendsto_third ((hgrid.squareMass Ks hKs).comp hje)
  have hbnd : ∀ᶠ m in atTop, IsKernel (Ks (j m)) ∧
      IsKernel (reduceDisplacements (j m) D) ∧
      (∀ u, τ * reduceDisplacements (j m) D u / 2 ≤ Ks (j m) u) :=
    hje.eventually (hKs.1.and ((hgrid.kernel D hD hDs).and
      (hgrid.domination Ks hKs D hD hDs τ hτ hdom)))
  have hineq : ∀ᶠ m in atTop,
      (∀ h : ℝ, 0 < h → h ≤ t * τ / 2 →
        |finiteKernelMoment (Ks (j m)) (reduceDisplacements (j m) D) t γ - overlapMoment (μ t γ) 2| ≤
          bondSecantError t (secantConstant Cα t) (finiteSquaredMass (Ks (j m))) h) ∧
      (0 < γ → ∀ h : ℝ, 0 < h → h ≤ γ / 2 →
        |finiteMeanOverlap (Ks (j m)) t γ - overlapMoment (μ t γ) 1| ≤
          fieldSecantError γ (secantConstant Cα t) (finiteSquaredMass (Ks (j m))) h) := by
    filter_upwards [hbnd] with m hm
    exact hfinite (Torus d (j m)) (torus_card_ge_two hd _) (Ks (j m))
      (reduceDisplacements (j m) D) hm.1 (finiteProbability_of_kernel hm.2.1)
      t γ (1 / 3) τ ht hγ (by norm_num) (by norm_num) hτ hτ₁ hm.2.2
  constructor
  · intro h hh hc
    have hg := ((hconverges.bond Ks hKs j L hsub D hDs).sub_const (overlapMoment (μ t γ) 2)).abs
    have herr : Tendsto (fun m => bondSecantError t (secantConstant Cα t)
        (finiteSquaredMass (Ks (j m))) h) atTop
        (𝓝 (bondSecantError t (secantConstant Cα t) (kernelSquareMass K) h)) := by
      exact tendsto_const_nhds.add ((tendsto_const_nhds.mul hb).div_const h)
    exact le_of_tendsto_of_tendsto hg herr (hineq.mono fun _ hm => hm.1 h hh hc)
  · intro hγpos h hh hc
    have hg := ((hconverges.field Ks hKs j L hsub).sub_const (overlapMoment (μ t γ) 1)).abs
    have herr : Tendsto (fun m => fieldSecantError γ (secantConstant Cα t)
        (finiteSquaredMass (Ks (j m))) h) atTop
        (𝓝 (fieldSecantError γ (secantConstant Cα t) (kernelSquareMass K) h)) := by
      exact tendsto_const_nhds.add ((tendsto_const_nhds.mul hb).div_const h)
    exact le_of_tendsto_of_tendsto hg herr (hineq.mono fun _ hm => hm.2 hγpos h hh hc)

end
end SpinGlass
