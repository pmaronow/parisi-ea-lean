module
public import Parisi.PinProducts.Statements.Gaussian

namespace Parisi.PinProducts.Proofs

open MeasureTheory

private instance ppgStandardProb : IsProbabilityMeasure Parisi.standard := by
  unfold Parisi.standard
  infer_instance

private lemma ppg_idle_factor (p : Parisi.Parameters) (d : Parisi.Dim) (x : ℝ) :
    Parisi.PP.factor p d Parisi.PP.Tag.idle x = 1 := by
  simp [Parisi.PP.factor, Parisi.PP.scaled, Parisi.PP.intercept]

private lemma ppg_idle_moment (p : Parisi.Parameters) (d : Parisi.Dim) :
    (∫ x, Parisi.PP.factor p d Parisi.PP.Tag.idle x ^ 4 ∂Parisi.standard) = 1 := by
  simp only [ppg_idle_factor]
  simp [MeasureTheory.integral_const]

private lemma ppg_fourth_nonneg (p : Parisi.Parameters) (d : Parisi.Dim) (c : Parisi.PP.Tag) :
    0 ≤ ∫ x, Parisi.PP.factor p d c x ^ 4 ∂Parisi.standard := by
  have h : ∀ x : ℝ, 0 ≤ Parisi.PP.factor p d c x ^ 4 := fun x => by positivity
  exact MeasureTheory.integral_nonneg h

public theorem PPGCountFactors : Parisi.PPGCountFactorsStatement := by
  intro p d H q hH I _ w
  have hq0 : ∀ c, 0 ≤ q c := fun c => ppg_fourth_nonneg p d c
  have h1 : q Parisi.PP.Tag.idle = 1 := ppg_idle_moment p d
  have hpred : ∀ i, q (w i) ≠ 1 → w i ≠ Parisi.PP.Tag.idle :=
    fun i hne hc => hne (by rw [hc]; exact h1)
  have hfilt : ∏ i ∈ Finset.univ.filter (fun i => w i ≠ Parisi.PP.Tag.idle), q (w i) =
      ∏ i, q (w i) :=
    Finset.prod_filter_of_ne (fun i _ hne => hpred i hne)
  have hprod : ∏ i, q (w i) =
      ∏ i ∈ Finset.univ.filter (fun i => w i ≠ Parisi.PP.Tag.idle), q (w i) :=
    hfilt.symm
  have hcard : (Finset.univ.filter (fun i => w i ≠ Parisi.PP.Tag.idle)).card =
      Parisi.PP.cost w := rfl
  have hnn : 0 ≤ ∏ i, q (w i) := Finset.prod_nonneg (fun i _ => hq0 (w i))
  have hub : ∏ i, q (w i) ≤ H ^ Parisi.PP.cost w := by
    rw [hprod, ← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => hq0 (w i)) (fun i _ => (hH (w i)).2)
  exact ⟨hnn, hub⟩

end Parisi.PinProducts.Proofs
