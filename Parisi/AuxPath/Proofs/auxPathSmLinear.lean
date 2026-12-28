module
public import Parisi.AuxPath.Statements.Smooth

namespace Parisi.AuxPath.Proofs

open Parisi Parisi.Spatial

private noncomputable def alsmCoord {ι J : Type} [Fintype ι] (c : ι → ℝ) (g : ι → J) :
    (J → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i, c i * z (g i)
  map_add' z w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private lemma alsmCoord_apply {ι J : Type} [Fintype ι] (c : ι → ℝ) (g : ι → J) (z : J → ℝ) :
    alsmCoord c g z = ∑ i, c i * z (g i) := rfl

private noncomputable def alsmPathCoef (d : Dim) (s : ℝ) (k : ℕ) (j : Fin (Spatial.depth d)) : ℝ :=
  s * Real.sqrt (Spatial.delta d) * (if j.val < k then 1 else 0)

private lemma alsmEnergy_eq (p : Parameters) (d : Dim) (L : Side) (σ : Spin (Torus d L))
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    profileEnergy p (torusK d L) (noisePart z) σ =
      ∑ e : Features (Torus d L), (amplitudes p (torusK d L) e * feature σ e) * z (Sum.inl e) := by
  simp only [profileEnergy, amplitudeEnergy, noisePart]
  exact Finset.sum_congr rfl fun e _ => by ring

private lemma alsmPath_eq (d : Dim) (L : Side) (s : ℝ) (k : ℕ) (a : Torus d L)
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    s * pathAt (pathPart z) k a =
      ∑ j : Fin (Spatial.depth d), alsmPathCoef d s k j * z (Sum.inr (j, a)) := by
  simp only [pathAt, pathPart, alsmPathCoef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma alsmTwist_eq (d : Dim) (L : Side) (s : ℝ) (σ : Spin (Torus d L))
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    twist (fun _ => s) (pathAt (pathPart z) (Spatial.depth d)) σ =
      ∑ x : Torus d L, sign (σ x) *
        ∑ j : Fin (Spatial.depth d), alsmPathCoef d s (Spatial.depth d) j * z (Sum.inr (j, x)) := by
  simp only [twist]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination (sign (σ x)) * alsmPath_eq d L s (Spatial.depth d) x z

private noncomputable def alsmBlock (p : Parameters) (d : Dim) (L : Side) (s : ℝ) (k : ℕ) :
    (Parisi.Spatial.Inputs d L → ℝ) →ₗ[ℝ] AuxPathSmSpace d L :=
  LinearMap.prod
    (LinearMap.pi fun σ : Spin (Torus d L) =>
      alsmCoord (fun e : Features (Torus d L) => amplitudes p (torusK d L) e * feature σ e)
        (fun e => (Sum.inl e : Parisi.Spatial.Inputs d L)))
    (LinearMap.pi fun a : Torus d L =>
      alsmCoord (alsmPathCoef d s k) (fun j => (Sum.inr (j, a) : Parisi.Spatial.Inputs d L)))

private lemma alsmBlock_apply (p : Parameters) (d : Dim) (L : Side) (s : ℝ) (k : ℕ)
    (z : Parisi.Spatial.Inputs d L → ℝ) :
    alsmBlock p d L s k z =
      (fun σ : Spin (Torus d L) =>
        alsmCoord (fun e : Features (Torus d L) => amplitudes p (torusK d L) e * feature σ e)
          (fun e => (Sum.inl e : Parisi.Spatial.Inputs d L)) z,
       fun a : Torus d L =>
        alsmCoord (alsmPathCoef d s k) (fun j => (Sum.inr (j, a) : Parisi.Spatial.Inputs d L)) z) :=
  rfl

private noncomputable def alsmTerminal (p : Parameters) (d : Dim) (L : Side) (s : ℝ)
    (σ : Spin (Torus d L)) : (Parisi.Spatial.Inputs d L → ℝ) →ₗ[ℝ] ℝ :=
  alsmCoord (fun e : Features (Torus d L) => amplitudes p (torusK d L) e * feature σ e)
      (fun e => (Sum.inl e : Parisi.Spatial.Inputs d L)) +
    alsmCoord (fun xj : Torus d L × Fin (Spatial.depth d) =>
        sign (σ xj.1) * alsmPathCoef d s (Spatial.depth d) xj.2)
      (fun xj => (Sum.inr (xj.2, xj.1) : Parisi.Spatial.Inputs d L))

public theorem auxPathSmLinear : Parisi.auxPathSmLinearStatement := by
  unfold Parisi.auxPathSmLinearStatement Parisi.auxPathSmLinearMaps
  intro p d L s
  refine ⟨fun k => ⟨LinearMap.toContinuousLinearMap (alsmBlock p d L s k), fun z => ?_⟩,
    fun σ => ⟨LinearMap.toContinuousLinearMap (alsmTerminal p d L s σ), fun z => ?_⟩⟩
  · simp only [LinearMap.coe_toContinuousLinearMap']
    refine Prod.ext ?_ ?_
    · funext σ
      simp only [alsmBlock_apply, alsmCoord_apply, alsmEnergy_eq]
    · funext a
      simp only [alsmBlock_apply, alsmCoord_apply, alsmPath_eq]
  · simp only [LinearMap.coe_toContinuousLinearMap']
    simp only [alsmTerminal, LinearMap.add_apply, alsmCoord_apply, alsmEnergy_eq, alsmTwist_eq,
      Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

end Parisi.AuxPath.Proofs
