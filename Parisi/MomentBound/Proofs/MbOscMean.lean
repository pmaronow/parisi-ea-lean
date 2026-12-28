module
public import Parisi.MomentBound.Statements.Tests

namespace Parisi.MomentBound.Proofs

private theorem first_swap {d : Dim} {L : Side} (x y : Torus d L)
    (F : Parisi.Spatial.Test d L) (hF : Parisi.Spatial.First 2 F) :
    Parisi.Spatial.First 2 (Parisi.Spatial.swapTest x y F) := by
  intro σ τ h
  apply hF
  intro i hi
  simp only [h i hi]

private theorem change_eq {d : Dim} {L : Side} (F : Parisi.Spatial.Field d L)
    (hF : Parisi.Spatial.FieldFirst 2 F) (x s y : Torus d L)
    (σ τ : Parisi.Spatial.Config d L) (h : ∀ i < 2, σ i = τ i) :
    Parisi.mbChange F σ x s y = Parisi.mbChange F τ x s y := by
  have h1 : F σ x = F τ x := hF x σ τ h
  have h2 : Parisi.Spatial.swapTest y (y + s) (fun τ' => F τ' x) σ =
      Parisi.Spatial.swapTest y (y + s) (fun τ' => F τ' x) τ :=
    first_swap y (y + s) (fun τ' => F τ' x) (hF x) σ τ h
  simp only [Parisi.mbChange]
  rw [h1, h2]

private theorem first_norm {d : Dim} {L : Side} (F : Parisi.Spatial.Field d L)
    (hF : Parisi.Spatial.FieldFirst 2 F) (x s : Torus d L) :
    Parisi.Spatial.First 2 (fun σ => Real.sqrt (∑ y, Parisi.mbChange F σ x s y ^ 2)) := by
  intro σ τ h
  show Real.sqrt (∑ y, Parisi.mbChange F σ x s y ^ 2) =
    Real.sqrt (∑ y, Parisi.mbChange F τ x s y ^ 2)
  congr 1
  exact Finset.sum_congr rfl fun y _ => by rw [change_eq F hF x s y σ τ h]

private theorem first_pow {d : Dim} {L : Side} (F : Parisi.Spatial.Field d L)
    (hF : Parisi.Spatial.FieldFirst 2 F) (x : Torus d L) (k : ℕ) :
    Parisi.Spatial.First 2 (fun σ => |F σ x| ^ k) := by
  intro σ τ h
  have h1 : F σ x = F τ x := hF x σ τ h
  show |F σ x| ^ k = |F τ x| ^ k
  rw [h1]

private theorem weighted_affine {ι : Type*} [Fintype ι] (w g : ι → ℝ) (C k : ℝ)
    (hw1 : ∑ q, w q = 1) :
    ∑ q, w q * (C * (g q + k)) = C * (∑ q, w q * g q + k) := by
  have h1 : ∀ q, w q * (C * (g q + k)) = C * (w q * g q) + (C * k) * w q :=
    fun q => by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one]
  ring

public theorem MbOscMean : Parisi.MbOscMeanStatement := by
  intro p d L i m hL hX hP hpt x s
  obtain ⟨w, hw0, hw1, -, hexp⟩ := hL
  have hA : Parisi.Spatial.First 2
      (fun σ => Real.sqrt (∑ y, Parisi.mbChange (Parisi.mbPower d L m) σ x s y ^ 2)) :=
    first_norm _ hP x s
  have hB : Parisi.Spatial.First 2
      (fun σ => |Parisi.mbX d L σ x| ^ (2 * m - 2)) :=
    first_pow _ hX x (2 * m - 2)
  have eA : Parisi.Spatial.expect p i (∅ : Finset (Torus d L))
      (fun σ => Real.sqrt (∑ y, Parisi.mbChange (Parisi.mbPower d L m) σ x s y ^ 2)) =
      ∑ q, w q * Real.sqrt
        (∑ y, Parisi.mbChange (Parisi.mbPower d L m) (Parisi.mbFill q) x s y ^ 2) :=
    hexp _ hA
  have eB : Parisi.Spatial.expect p i (∅ : Finset (Torus d L))
      (fun σ => |Parisi.mbX d L σ x| ^ (2 * m - 2)) =
      ∑ q, w q * |Parisi.mbX d L (Parisi.mbFill q) x| ^ (2 * m - 2) :=
    hexp _ hB
  rw [eA, eB]
  exact le_of_le_of_eq
    (Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hpt (Parisi.mbFill q) x s) (hw0 q))
    (weighted_affine w (fun q => |Parisi.mbX d L (Parisi.mbFill q) x| ^ (2 * m - 2))
      (128 ^ m * Real.rpow d.val ((-1 : ℝ) / 2)) ((1 / (d.val : ℝ)) ^ (2 * m - 2)) hw1)

end Parisi.MomentBound.Proofs
