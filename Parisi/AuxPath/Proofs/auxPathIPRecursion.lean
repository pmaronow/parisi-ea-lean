module
public import Parisi.AuxPath.Statements.IPLog

namespace Parisi.AuxPath.Proofs

open MeasureTheory

private theorem logMean_map_eq {Y A : Type} [MeasurableSpace Y] [MeasurableSpace A]
    (μ : Measure Y) (f : Y → A) (hf : Measurable f) (b : ℝ) (G : A → ℝ) (hG : Measurable G) :
    OAI.IsingPerceptron.logMean b (μ.map f) G =
      OAI.IsingPerceptron.logMean b μ (fun y => G (f y)) := by
  have hfm : Measurable (fun a => Real.exp (b * G a)) := (measurable_const.mul hG).exp
  unfold OAI.IsingPerceptron.logMean
  rw [integral_map hf.aemeasurable hfm.aestronglyMeasurable]

private theorem measurable_shift_recursion {E : Type} [MeasurableSpace E] [Add E]
    [MeasurableAdd₂ E] (n : ℕ) (b : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure E) {F : E → ℝ}
    (hF : Measurable F) (s : E) :
    Measurable (fun a : E =>
      OAI.IsingPerceptron.cascadeRecursion n b μ (fun _ p => p.1 + p.2) F (s + a)) := by
  have h := OAI.IsingPerceptron.measurable_cascadeRecursion n b μ
    (u := fun (_ : ℕ) (p : E × E) => p.1 + p.2) (F := F)
    (fun _ => measurable_fst.add measurable_snd) hF
  exact h.comp (measurable_const.add measurable_id)

public theorem auxPathIPRecursion : Parisi.auxPathIPRecursionStatement := by
  unfold Parisi.auxPathIPRecursionStatement
  intro hU hA d L H s hm j
  induction j with
  | zero =>
    intro _ x
    exact congrArg Real.log (hU d L H x)
  | succ j ih =>
    intro hj x
    have hlev : ((Parisi.Spatial.levels d : ℕ) : ℝ) = (Parisi.Spatial.depth d : ℝ) + 1 := by
      simp [Parisi.Spatial.levels]
    have hexp : Parisi.AuxPath.IP.ipExponent d (Parisi.Spatial.depth d - (j + 1) + 0) =
        ((Parisi.Spatial.levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / (Parisi.Spatial.levels d : ℝ) := by
      unfold Parisi.AuxPath.IP.ipExponent
      rw [Nat.add_zero, Nat.cast_sub hj, hlev]
      ring
    have hbfun : (fun k : ℕ =>
        Parisi.AuxPath.IP.ipExponent d (Parisi.Spatial.depth d - (j + 1) + (k + 1))) =
        (fun i : ℕ => Parisi.AuxPath.IP.ipExponent d (Parisi.Spatial.depth d - j + i)) := by
      funext k
      congr 1
      omega
    have hshift : ∀ y, OAI.IsingPerceptron.cascadeRecursion j
        (fun k : ℕ => Parisi.AuxPath.IP.ipExponent d (Parisi.Spatial.depth d - (j + 1) + (k + 1)))
        (fun _ => Parisi.AuxPath.IP.energyLaw d L s) (fun _ p => p.1 + p.2)
        (OAI.IsingPerceptron.finiteLogIntegral (Parisi.AuxPath.IP.spinRef d L).toMeasure)
        (Parisi.AuxPath.IP.fixed H x + Parisi.AuxPath.IP.stepEnergy d L s y) =
        Parisi.Spatial.backward H s j
          (fun a => x a + s * Real.sqrt (Parisi.Spatial.delta d) * y a) := by
      intro y
      rw [hA d L H s x y,
        ← ih (Nat.le_of_succ_le hj) (fun a => x a + s * Real.sqrt (Parisi.Spatial.delta d) * y a)]
      unfold Parisi.AuxPath.IP.recValue OAI.IsingPerceptron.energyRecursion
      rw [hbfun]
    have hLhs : Parisi.AuxPath.IP.recValue H s (j + 1) x =
        OAI.IsingPerceptron.logMean
          (((Parisi.Spatial.levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / (Parisi.Spatial.levels d : ℝ))
          ((Parisi.iid (Parisi.Torus d L)).toMeasure.map (Parisi.AuxPath.IP.stepEnergy d L s))
          (fun a => OAI.IsingPerceptron.cascadeRecursion j
            (fun k : ℕ => Parisi.AuxPath.IP.ipExponent d (Parisi.Spatial.depth d - (j + 1) + (k + 1)))
            (fun _ => Parisi.AuxPath.IP.energyLaw d L s) (fun _ p => p.1 + p.2)
            (OAI.IsingPerceptron.finiteLogIntegral (Parisi.AuxPath.IP.spinRef d L).toMeasure)
            (Parisi.AuxPath.IP.fixed H x + a)) := by
      rw [← hexp]
      rfl
    have hRhs : Parisi.Spatial.backward H s (j + 1) x =
        OAI.IsingPerceptron.logMean
          (((Parisi.Spatial.levels d : ℝ) - ((j + 1 : ℕ) : ℝ)) / (Parisi.Spatial.levels d : ℝ))
          (Parisi.iid (Parisi.Torus d L)).toMeasure
          (fun y => Parisi.Spatial.backward H s j
            (fun a => x a + s * Real.sqrt (Parisi.Spatial.delta d) * y a)) := rfl
    have hG := measurable_shift_recursion j
      (fun k : ℕ => Parisi.AuxPath.IP.ipExponent d (Parisi.Spatial.depth d - (j + 1) + (k + 1)))
      (fun _ => Parisi.AuxPath.IP.energyLaw d L s)
      (OAI.IsingPerceptron.measurable_finiteLogIntegral
        (Parisi.AuxPath.IP.spinRef d L).toMeasure)
      (Parisi.AuxPath.IP.fixed H x)
    rw [hLhs, hRhs, logMean_map_eq _ _ hm _ _ hG]
    simp only [hshift]

end Parisi.AuxPath.Proofs
