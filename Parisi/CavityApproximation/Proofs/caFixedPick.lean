module
public import Parisi.CavityApproximation.Statements.Selection

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory

private theorem caPick_measurable' {m n : ℕ} (r : Fin n → Fin m) :
    Measurable (Parisi.caPick r) :=
  Measurable.of_eval (fun i => measurable_pi_apply (r i))

private theorem caAct_measurable' {m n : ℕ} (B : Fin n → Parisi.CaVec m) :
    Measurable (Parisi.caAct B) := by
  have hc : Continuous (Parisi.caAct B) := by
    unfold Parisi.caAct
    fun_prop
  exact hc.measurable

private theorem selected_rows {C : ℝ} (p : Parisi.Parameters) {m n : ℕ}
    (R : Parisi.Overlaps C) (B : Parisi.Overlaps C → Fin m → Parisi.CaVec m)
    (hrows : Parisi.caRows (Parisi.caCov p m R) (B R))
    (r : Fin n → Fin m) (e : Equiv.Perm ℕ) (he : ∀ i, e i.val = (r i).val) :
    Parisi.caRows (Parisi.caCov p n (Parisi.caRotate e R)) (fun i => B R (r i)) := by
  unfold Parisi.caRows
  intro i k
  have h := hrows (r i) (r k)
  simp only [Parisi.caCov, Matrix.of_apply] at h
  simp only [Parisi.caCov, Parisi.caRotate, Matrix.of_apply, he i, he k]
  exact h

public theorem caFixedPick : Parisi.caFixedPickStatement := by
  unfold Parisi.caFixedPickStatement
  intro hreal hfac p C m n r e he R hR
  obtain ⟨B, hB⟩ := hfac p C m
  unfold Parisi.caFactor at hB
  have hrowsM : Parisi.caRows (Parisi.caCov p m R) (B R) := hB.2 R hR
  have h1 := hreal p C m m R (B R) hrowsM
  have hrowsN := selected_rows (p := p) R B hrowsM r e he
  have h2 := hreal p C n m (Parisi.caRotate e R) (fun i => B R (r i)) hrowsN
  have hfun : (Parisi.caPick r) ∘ (Parisi.caAct (B R)) =
      Parisi.caAct (fun i => B R (r i)) := rfl
  rw [← h1, ← h2, MeasureTheory.Measure.map_map (caPick_measurable' r)
    (caAct_measurable' (B R)), hfun]

end Parisi.CavityApproximation.Proofs
