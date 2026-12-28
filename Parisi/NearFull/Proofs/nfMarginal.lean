module
public import Parisi.NearFull.Statements.Transfer

namespace Parisi.NearFull.Proofs

open MeasureTheory

private theorem nfMarginal_integral_eq_sum {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) :
    ∫ x, f x ∂μ = ∑ x, μ.real {x} * f x := by
  rw [integral_fintype (μ := μ) (f := f) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul]

private theorem nfMarginal_twoPoint_eq_sum {V : Type} [Fintype V] [DecidableEq V] (G : Law (Spin V))
    (x y : V) :
    twoPoint G x y = ∑ σ : Spin V, G.toMeasure.real {σ} * (Parisi.sign (σ x) * Parisi.sign (σ y)) := by
  unfold twoPoint
  exact nfMarginal_integral_eq_sum G.toMeasure _

private theorem nfMarginal_right_sum {W : Type} [Fintype W] [DecidableEq W] (G : Spin W → ℝ) :
    ∑ b : Spin W, (boltzmann G).toMeasure.real {b} = 1 := by
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

private theorem nfMarginal_core {U W V : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] (e : U ⊕ W ≃ V) (H : Spin V → ℝ) (F : Spin U → ℝ)
    (G : Spin W → ℝ) (hprod : nfProduct e H F G) (i j : U) :
    twoPoint (boltzmann H) (nfLeft e i) (nfLeft e j) = twoPoint (boltzmann F) i j := by

  let E : Spin V ≃ Spin U × Spin W :=
    { toFun := fun σ => (σ ∘ nfLeft e, σ ∘ nfRight e)
      invFun := fun p v => Sum.elim p.1 p.2 (e.symm v)
      left_inv := fun σ => by
        funext v
        obtain ⟨x, rfl⟩ := e.surjective v
        simp only [Equiv.symm_apply_apply]
        cases x <;> rfl
      right_inv := fun p => by
        apply Prod.ext
        · funext u
          simp [nfLeft]
        · funext w
          simp [nfRight] }
  rw [nfMarginal_twoPoint_eq_sum, nfMarginal_twoPoint_eq_sum]
  calc ∑ σ : Spin V, (boltzmann H).toMeasure.real {σ} *
        (Parisi.sign (σ (nfLeft e i)) * Parisi.sign (σ (nfLeft e j)))
      = ∑ p : Spin U × Spin W, (boltzmann H).toMeasure.real {E.symm p} *
          (Parisi.sign (E.symm p (nfLeft e i)) * Parisi.sign (E.symm p (nfLeft e j))) :=
        (E.symm.sum_comp _).symm
    _ = ∑ p : Spin U × Spin W, ((boltzmann F).toMeasure.real {p.1} *
          (Parisi.sign (p.1 i) * Parisi.sign (p.1 j))) * (boltzmann G).toMeasure.real {p.2} := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1 : E.symm p ∘ nfLeft e = p.1 := congrArg Prod.fst (E.apply_symm_apply p)
        have h2 : E.symm p ∘ nfRight e = p.2 := congrArg Prod.snd (E.apply_symm_apply p)
        have h3 : E.symm p (nfLeft e i) = p.1 i := congrFun h1 i
        have h4 : E.symm p (nfLeft e j) = p.1 j := congrFun h1 j
        rw [hprod (E.symm p), h1, h2, h3, h4]
        ring
    _ = ∑ a : Spin U, ∑ b : Spin W, ((boltzmann F).toMeasure.real {a} *
          (Parisi.sign (a i) * Parisi.sign (a j))) * (boltzmann G).toMeasure.real {b} :=
        Fintype.sum_prod_type _
    _ = ∑ a : Spin U, (boltzmann F).toMeasure.real {a} *
          (Parisi.sign (a i) * Parisi.sign (a j)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, nfMarginal_right_sum, mul_one]

public theorem nfMarginal : Parisi.nfMarginalStatement := by
  unfold Parisi.nfMarginalStatement
  intro U W V _ _ _ _ _ _ e H F G hprod i j
  exact nfMarginal_core e H F G hprod i j

end Parisi.NearFull.Proofs
