module
public import Parisi.AuxPath.Statements.Moments

namespace Parisi.AuxPath.Proofs

open MeasureTheory Spatial

variable {d : Dim} {L : Side}

private def spinIndicator (σ : Cube d L) (j : ℕ) : Pay d L j :=
  fun _ τ => if τ = σ then 1 else 0

private lemma measurable_spin_fun {j : ℕ} (g : Cube d L → ℝ) :
    Measurable (Function.uncurry (fun _ : Hist d L j => g)) :=
  (measurable_of_countable g).comp measurable_snd

private lemma weight_spinIndicator (H : Cube d L → ℝ) (j : ℕ) (x : Vec d L)
    (σ : Cube d L) (u : Hist d L j) :
    weight H 1 j x (spinIndicator σ j) u = Real.exp (logD H 1 j x u σ) := by
  simp [weight, spinIndicator]

private lemma integrable_spin {H : Cube d L → ℝ} {j : ℕ} {x : Vec d L}
    (hf : flatAt H 1 j) (σ : Cube d L) :
    Integrable (fun u => Real.exp (logD H 1 j x u σ)) (baseLaw d L j) := by
  have hmeas : Measurable (Function.uncurry (spinIndicator (d := d) (L := L) σ j)) :=
    (measurable_of_countable (fun τ : Cube d L => if τ = σ then (1 : ℝ) else 0)).comp
      measurable_snd
  have hbound : ∀ (w : Hist d L j) (τ : Cube d L), |spinIndicator σ j w τ| ≤ 1 := by
    intro w τ
    simp only [spinIndicator]
    split_ifs <;> simp
  have hallowed : allowed (spinIndicator σ j) 1 := ⟨zero_le_one, hmeas, hbound⟩
  have hint := ((hf x).2 (spinIndicator σ j) 1 hallowed).1
  have heq : (fun u => Real.exp (logD H 1 j x u σ)) =
      weight H 1 j x (spinIndicator σ j) := by
    funext u
    exact (weight_spinIndicator H j x σ u).symm
  rw [heq]
  exact hint

private lemma walk_const {H : Cube d L → ℝ} {j : ℕ} {x : Vec d L}
    (hf : flatAt H 1 j) (B : Cube d L → ℝ) :
    ∫ u, (∑ σ, Real.exp (logD H 1 j x u σ) * B σ) ∂baseLaw d L j =
      walk H 1 j x (fun _ => B) := by
  have hmeas : Measurable (Function.uncurry (fun _ : Hist d L j => B)) :=
    measurable_spin_fun B
  have hbound : ∀ (w : Hist d L j) (σ : Cube d L),
      |(fun _ : Hist d L j => B) w σ| ≤ ∑ τ, |B τ| := by
    intro w σ
    exact Finset.single_le_sum (f := fun τ => |B τ|) (fun τ _ => abs_nonneg _)
      (Finset.mem_univ σ)
  have hallowed : allowed (fun _ : Hist d L j => B) (∑ τ, |B τ|) :=
    ⟨Finset.sum_nonneg fun τ _ => abs_nonneg _, hmeas, hbound⟩
  exact ((hf x).2 (fun _ : Hist d L j => B) (∑ τ, |B τ|) hallowed).2

public theorem auxPathSpinLaw : Parisi.auxPathSpinLawStatement := by
  unfold auxPathSpinLawStatement
  intro flat d L ha H j hj x hwalk
  have hf : flatAt H 1 j := flat d L ha H 1 j hj
  unfold firstLaw
  refine ⟨fun σ => ∫ u, Real.exp (logD H 1 j x u σ) ∂baseLaw d L j, ?_, ?_, ?_⟩
  · intro σ
    exact integral_nonneg fun u => (Real.exp_pos _).le
  · have hsum : ∑ σ, ∫ u, Real.exp (logD H 1 j x u σ) ∂baseLaw d L j
        = ∫ u, weight H 1 j x (fun _ _ => 1) u ∂baseLaw d L j := by
      rw [← integral_finsetSum Finset.univ (fun σ _ => integrable_spin hf σ)]
      congr 1
      funext u
      simp [weight]
    rw [hsum]
    have hm : Integrable (weight H 1 j x (fun _ _ => 1)) (baseLaw d L j) ∧
        (∫ u, weight H 1 j x (fun _ _ => 1) u ∂baseLaw d L j) = 1 := (hf x).1
    exact hm.2
  · intro B
    rw [hwalk B, ← walk_const hf B]
    rw [integral_finsetSum Finset.univ
      (fun σ _ => (integrable_spin hf σ).mul_const (B σ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_mul_const]

end Parisi.AuxPath.Proofs
