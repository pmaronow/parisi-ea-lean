module
public import Parisi.AuxKernel.Statements.Fields

namespace Parisi.AuxKernel.Proofs

open MeasureTheory ProbabilityTheory

private noncomputable def siteA (D : ℕ) (T : Type) [DecidableEq T] (δ : ℝ) (x : T)
    (p : Fin D × T) : ℝ :=
  if p.2 = x then Real.sqrt δ else 0

private noncomputable def siteB (D : ℕ) (T : Type) [DecidableEq T] (δ : ℝ) (x y : T) : ℝ :=
  if y = x then Real.sqrt ((D : ℝ) * δ) else 0

private theorem siteA_self (D : ℕ) (T : Type) [DecidableEq T] (δ : ℝ) (x : T) (i : Fin D) :
    siteA D T δ x (i, x) = Real.sqrt δ := by
  simp [siteA]

private theorem siteB_self (D : ℕ) (T : Type) [DecidableEq T] (δ : ℝ) (x : T) :
    siteB D T δ x x = Real.sqrt ((D : ℝ) * δ) := by
  simp [siteB]

private theorem lin_siteA (D : ℕ) (T : Type) [Fintype T] [DecidableEq T] (δ : ℝ) (x : T)
    (z : Fin D × T → ℝ) :
    Parisi.Local.lin (siteA D T δ x) z = Real.sqrt δ * ∑ i : Fin D, z (i, x) := by
  unfold Parisi.Local.lin
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single x]
  · simp [siteA, Finset.mul_sum]
  · intro b _ hb
    simp [siteA, hb]
  · intro h
    exact absurd (Finset.mem_univ x) h

private theorem lin_siteB (D : ℕ) (T : Type) [Fintype T] [DecidableEq T] (δ : ℝ) (x : T)
    (z : T → ℝ) :
    Parisi.Local.lin (siteB D T δ x) z = Real.sqrt ((D : ℝ) * δ) * z x := by
  unfold Parisi.Local.lin
  simp [siteB]

private theorem siteGram (D : ℕ) (T : Type) [Fintype T] [DecidableEq T] (δ : ℝ) (hδ : 0 < δ)
    (x x' : T) :
    Parisi.Local.lin (siteA D T δ x) (siteA D T δ x') =
      Parisi.Local.lin (siteB D T δ x) (siteB D T δ x') := by
  have hD : 0 ≤ (D : ℝ) * δ := by positivity
  rw [lin_siteA, lin_siteB]
  by_cases h : x = x'
  · subst h
    have h1 := Real.mul_self_sqrt hδ.le
    have h2 := Real.mul_self_sqrt hD
    simp only [siteA_self, siteB_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linear_combination (D : ℝ) * h1 - h2
  · simp [siteA, siteB, h]

private theorem site_law (D : ℕ) (T : Type) [Fintype T] [DecidableEq T] (δ : ℝ) (hδ : 0 < δ)
    (hG : Parisi.Contracts.GaussianStatement) :
    MeasurePreserving (fun z : Fin D × T → ℝ => fun x : T => Real.sqrt δ * ∑ i : Fin D, z (i, x))
      (Parisi.iid (Fin D × T)).toMeasure
      (Measure.infinitePi fun _ : T => gaussianReal 0 ((D : ℝ) * δ).toNNReal) := by
  have hD : 0 ≤ (D : ℝ) * δ := by positivity
  unfold Parisi.Contracts.GaussianStatement at hG
  have hGram := hG.2.2.2.2 (Fin D × T) T T (siteA D T δ) (siteB D T δ) (siteGram D T δ hδ)
  have hM := congrArg ProbabilityMeasure.toMeasure hGram
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at hM
  have hF : (fun z : Fin D × T → ℝ => fun x : T => Parisi.Local.lin (siteA D T δ x) z) =
      fun z => fun x => Real.sqrt δ * ∑ i : Fin D, z (i, x) :=
    funext fun z => funext fun x => lin_siteA D T δ x z
  have hH : (fun z : T → ℝ => fun x : T => Parisi.Local.lin (siteB D T δ x) z) =
      fun z => fun x => Real.sqrt ((D : ℝ) * δ) * z x :=
    funext fun z => funext fun x => lin_siteB D T δ x z
  rw [hF, hH] at hM
  refine ⟨?_, ?_⟩
  · fun_prop
  · have hT : (Parisi.iid T).toMeasure = Measure.infinitePi fun _ : T => gaussianReal 0 1 := rfl
    have hmap := Measure.infinitePi_map_pi (μ := fun _ : T => gaussianReal 0 1)
      (f := fun _ (t : ℝ) => Real.sqrt ((D : ℝ) * δ) * t) (fun _ => by fun_prop)
    beta_reduce at hmap
    rw [hM, hT, hmap]
    congr 1
    funext _
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one, Real.coe_toNNReal _ hD,
      Real.sq_sqrt hD]

public theorem AKPathSiteLaw : Parisi.AKPathSiteLawStatement := by
  unfold Parisi.AKPathSiteLawStatement
  intro hG d L hδ
  have key : (fun z : Fin (Parisi.Spatial.depth d) × Parisi.Torus d L → ℝ =>
      Parisi.Spatial.pathAt (fun i x => z (i, x)) (Parisi.Spatial.depth d)) =
      fun z => fun x => Real.sqrt (Parisi.Spatial.delta d) *
        ∑ i : Fin (Parisi.Spatial.depth d), z (i, x) := by
    funext z x
    simp [Parisi.Spatial.pathAt, Fin.is_lt]
  rw [key]
  exact site_law (Parisi.Spatial.depth d) (Parisi.Torus d L) (Parisi.Spatial.delta d) hδ hG

end Parisi.AuxKernel.Proofs
