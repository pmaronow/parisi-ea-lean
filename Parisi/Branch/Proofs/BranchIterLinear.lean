module
public import Parisi.Branch.Statements.Field

namespace Parisi.Branch.Proofs

open MeasureTheory

private theorem iterLinear_inner {n : ℕ} (x : Parisi.Branch.Site n)
    (f u v : x.A → x.G → ℂ) (z : ℂ)
    (hf : Parisi.Branch.Site.sections x f) (hu : Parisi.Branch.Site.sections x u)
    (hv : Parisi.Branch.Site.sections x v) (a : x.A) :
    Integrable (fun g => f a g - u a g - z * v a g) x.μG ∧
      ∫ g, (f a g - u a g - z * v a g) ∂x.μG =
        (∫ g, f a g ∂x.μG) - (∫ g, u a g ∂x.μG) - z * (∫ g, v a g ∂x.μG) := by
  unfold Parisi.Branch.Site.sections at hf hu hv
  have hf' : Integrable (f a) x.μG := hf.1 a
  have hu' : Integrable (u a) x.μG := hu.1 a
  have hv' : Integrable (v a) x.μG := hv.1 a
  refine ⟨(hf'.sub hu').sub (hv'.const_mul z), ?_⟩
  have h1 : ∫ g, (f a g - u a g) ∂x.μG = (∫ g, f a g ∂x.μG) - (∫ g, u a g ∂x.μG) :=
    integral_sub hf' hu'
  have h2 : ∫ g, (z * v a g) ∂x.μG = z * (∫ g, v a g ∂x.μG) :=
    integral_const_mul z (v a)
  have h3 : ∫ g, (f a g - u a g - z * v a g) ∂x.μG =
      (∫ g, (f a g - u a g) ∂x.μG) - ∫ g, (z * v a g) ∂x.μG :=
    integral_sub (hf'.sub hu') (hv'.const_mul z)
  rw [h3, h1, h2]

private theorem iterLinear_sections {n : ℕ} (x : Parisi.Branch.Site n)
    (f u v : x.A → x.G → ℂ) (z : ℂ)
    (hf : Parisi.Branch.Site.sections x f) (hu : Parisi.Branch.Site.sections x u)
    (hv : Parisi.Branch.Site.sections x v) :
    Parisi.Branch.Site.sections x (fun a g => f a g - u a g - z * v a g) := by
  have hf2 := hf
  have hu2 := hu
  have hv2 := hv
  unfold Parisi.Branch.Site.sections at hf2 hu2 hv2 ⊢
  refine ⟨fun a => (iterLinear_inner x f u v z hf hu hv a).1, ?_⟩
  have heq : (fun a => ∫ g, (f a g - u a g - z * v a g) ∂x.μG) =
      fun a => (∫ g, f a g ∂x.μG) - (∫ g, u a g ∂x.μG) - z * (∫ g, v a g ∂x.μG) :=
    funext fun a => (iterLinear_inner x f u v z hf hu hv a).2
  rw [heq]
  exact (hf2.2.sub hu2.2).sub (hv2.2.const_mul z)

private theorem iterLinear_iter {n : ℕ} (x : Parisi.Branch.Site n)
    (f u v : x.A → x.G → ℂ) (z : ℂ)
    (hf : Parisi.Branch.Site.sections x f) (hu : Parisi.Branch.Site.sections x u)
    (hv : Parisi.Branch.Site.sections x v) :
    x.iter (fun a g => f a g - u a g - z * v a g) =
      x.iter f - x.iter u - z * x.iter v := by
  have hf2 := hf
  have hu2 := hu
  have hv2 := hv
  unfold Parisi.Branch.Site.sections at hf2 hu2 hv2
  unfold Parisi.Branch.Site.iter
  have heq : (fun a => ∫ g, (f a g - u a g - z * v a g) ∂x.μG) =
      fun a => (∫ g, f a g ∂x.μG) - (∫ g, u a g ∂x.μG) - z * (∫ g, v a g ∂x.μG) :=
    funext fun a => (iterLinear_inner x f u v z hf hu hv a).2
  have hA : ∫ a, ((∫ g, f a g ∂x.μG) - (∫ g, u a g ∂x.μG) - z * (∫ g, v a g ∂x.μG)) ∂x.μA =
      (∫ a, ((∫ g, f a g ∂x.μG) - (∫ g, u a g ∂x.μG)) ∂x.μA) -
        ∫ a, (z * (∫ g, v a g ∂x.μG)) ∂x.μA :=
    integral_sub (hf2.2.sub hu2.2) (hv2.2.const_mul z)
  have hB : ∫ a, ((∫ g, f a g ∂x.μG) - (∫ g, u a g ∂x.μG)) ∂x.μA =
      (∫ a, (∫ g, f a g ∂x.μG) ∂x.μA) - ∫ a, (∫ g, u a g ∂x.μG) ∂x.μA :=
    integral_sub hf2.2 hu2.2
  have hC : ∫ a, (z * (∫ g, v a g ∂x.μG)) ∂x.μA =
      z * ∫ a, (∫ g, v a g ∂x.μG) ∂x.μA :=
    integral_const_mul z (fun a => ∫ g, v a g ∂x.μG)
  rw [heq, hA, hB, hC]

public theorem BranchIterLinear : Parisi.BranchIterLinearStatement := by
  intro n x f u v z hf hu hv
  dsimp only
  exact ⟨iterLinear_sections x f u v z hf hu hv, iterLinear_iter x f u v z hf hu hv⟩

end Parisi.Branch.Proofs
