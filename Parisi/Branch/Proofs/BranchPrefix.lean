module
public import Parisi.Branch.Statements.Site

namespace Parisi.Branch.Proofs

open MeasureTheory ProbabilityTheory
open Parisi Parisi.Branch Parisi.Local

private def prefixMap {V : Type} (k : ℕ) (σ : ℕ → Spin V) : Fin k → Spin V :=
  fun i => σ i.val

private lemma measurable_prefixMap {V : Type} (k : ℕ) :
    Measurable (prefixMap (V := V) k) :=
  Measurable.of_eval fun i : Fin k => measurable_pi_apply (i : ℕ)

private lemma pad_prefixMap {V : Type} (k : ℕ) (σ : ℕ → Spin V) (j : ℕ) (hj : j < k) :
    pad (prefixMap k σ) j = σ j := by
  simp [pad, prefixMap, hj]

private lemma block_eq {V : Type} (k : ℕ) (f : (ℕ → Spin V) → ℂ)
    (hb : isBlockTest k f) (σ : ℕ → Spin V) :
    f σ = f (pad (prefixMap k σ)) :=
  hb σ (pad (prefixMap k σ)) (fun j hj => (pad_prefixMap k σ j hj).symm)

private lemma map_prefix {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (G : Law (Spin V))
    (hR : Parisi.Contracts.ReplicasStatement) :
    (replicas G).toMeasure.map (prefixMap k) =
      Measure.pi (fun _ : Fin k => G.toMeasure) := by
  unfold Parisi.Contracts.ReplicasStatement at hR
  have h := (hR.1 (Spin V)).2 G k (fun i : Fin k => i.val) Fin.val_injective
  exact h

private lemma integral_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (H : Spin V → ℝ)
    (hmass : ∀ u : Fin k → Spin V,
      (Measure.pi (fun _ : Fin k => (boltzmann H).toMeasure)).real {u} = mass (bw H) u)
    (φ : (Fin k → Spin V) → E) :
    ∫ u, φ u ∂(Measure.pi (fun _ : Fin k => (boltzmann H).toMeasure)) =
      ∑ u, mass (n := k) (bw H) u • φ u := by
  have hint : Integrable φ (Measure.pi (fun _ : Fin k => (boltzmann H).toMeasure)) :=
    Integrable.of_finite
  rw [integral_fintype hint]
  exact Finset.sum_congr rfl fun u _ => by rw [hmass u]

private lemma integral_map_C {V : Type} [Fintype V] [DecidableEq V] (k : ℕ)
    (μ : Measure (ℕ → Spin V)) (φ : (Fin k → Spin V) → ℂ) :
    ∫ u, φ u ∂(μ.map (prefixMap k)) = ∫ σ, φ (prefixMap k σ) ∂μ :=
  integral_map (measurable_prefixMap k).aemeasurable (measurable_of_finite φ).aestronglyMeasurable

private lemma integral_map_R {V : Type} [Fintype V] [DecidableEq V] (k : ℕ)
    (μ : Measure (ℕ → Spin V)) (φ : (Fin k → Spin V) → ℝ) :
    ∫ u, φ u ∂(μ.map (prefixMap k)) = ∫ σ, φ (prefixMap k σ) ∂μ :=
  integral_map (measurable_prefixMap k).aemeasurable (measurable_of_finite φ).aestronglyMeasurable

public theorem BranchPrefix : Parisi.BranchPrefixStatement := by
  unfold Parisi.BranchPrefixStatement
  intro hR V _ _ H k f hb hmass
  unfold prefixScalars
  dsimp only
  set μ : Measure (ℕ → Spin V) := (replicas (boltzmann H)).toMeasure with hμ
  have hmeas : Measurable (prefixMap (V := V) k) := measurable_prefixMap k
  have hmap : μ.map (prefixMap k) =
      Measure.pi (fun _ : Fin k => (boltzmann H).toMeasure) :=
    map_prefix k (boltzmann H) hR
  have hpre : ∀ σ, f σ = f (pad (prefixMap k σ)) := block_eq k f hb
  have hint : ∀ φ : (Fin k → Spin V) → ℂ, Integrable (fun σ => φ (prefixMap k σ)) μ := by
    intro φ
    have h1 : Integrable φ (μ.map (prefixMap k)) := by
      rw [hmap]
      exact Integrable.of_finite
    exact (integrable_map_measure (measurable_of_finite φ).aestronglyMeasurable
      hmeas.aemeasurable).1 h1
  have hf : Integrable f μ := by
    have hfun : f = fun σ => (fun u => f (pad u)) (prefixMap k σ) := funext hpre
    rw [hfun]
    exact hint (fun u => f (pad u))
  refine ⟨hf, ?_, ?_⟩
  · calc ∫ σ, f σ ∂μ = ∫ σ, f (pad (prefixMap k σ)) ∂μ :=
          integral_congr_ae (ae_of_all _ hpre)
      _ = ∫ u, f (pad u) ∂(μ.map (prefixMap k)) :=
          (integral_map_C k μ (fun u => f (pad u))).symm
      _ = ∑ u, mass (n := k) (bw H) u • f (pad u) := by
          rw [hmap]
          exact integral_pi k H hmass _
      _ = cavg (mass (n := k) (bw H)) (fun u => f (pad u)) := by
          unfold cavg
          exact Finset.sum_congr rfl fun u _ => Complex.real_smul
  · calc ∫ σ, ‖f σ‖ ∂μ = ∫ σ, ‖f (pad (prefixMap k σ))‖ ∂μ :=
          integral_congr_ae (ae_of_all _ fun σ => congrArg (fun z : ℂ => ‖z‖) (hpre σ))
      _ = ∫ u, ‖f (pad u)‖ ∂(μ.map (prefixMap k)) :=
          (integral_map_R k μ (fun u => ‖f (pad u)‖)).symm
      _ = ∑ u, mass (n := k) (bw H) u • ‖f (pad u)‖ := by
          rw [hmap]
          exact integral_pi k H hmass _
      _ = avg (mass (n := k) (bw H)) (fun u => ‖f (pad u)‖) := by
          unfold avg
          simp only [smul_eq_mul]

end Parisi.Branch.Proofs
