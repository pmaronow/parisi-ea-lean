module
public import Parisi.OddExpansion.Statements.High

namespace Parisi.OddExpansion.Proofs

open Parisi Parisi.Spatial

private theorem first_mul_site {d : Dim} {L : Side} {n : ℕ} {F Y : Field d L}
    (x : Torus d L) (hF : FieldFirst n F) (hY : FieldFirst n Y) :
    First n (fun σ => F σ x * Y σ x) := by
  intro σ τ h
  have h1 : F σ x = F τ x := hF x σ τ h
  have h2 : Y σ x = Y τ x := hY x σ τ h
  show F σ x * Y σ x = F τ x * Y τ x
  rw [h1, h2]

private theorem sample_mean {d : Dim} {L : Side} {n : ℕ} {p : Parameters} {i : System}
    {q : OETuple d L n → ℝ}
    (hq : ∀ f : Test d L, First n f → expect p i ∅ f = ∑ u, q u * f (oeExtend u))
    {F Y : Field d L} (hF : FieldFirst n F) (hY : FieldFirst n Y) :
    mean (fun x => expect p i ∅ (fun σ => F σ x * Y σ x)) = oeDot q F Y := by
  unfold oeDot
  congr 1
  funext x
  exact hq _ (first_mul_site x hF hY)

public theorem oeSample : Parisi.oeSampleStatement := by
  unfold Parisi.oeSampleStatement
  intro d L n p i q hq F Y hF hY
  refine ⟨sample_mean hq hF hY, ?_⟩
  have hnorm : normSq p i F = oeDot q F F := by
    rw [← sample_mean hq hF hF]
    unfold normSq
    simp only [pow_two]
  unfold rms
  rw [hnorm]

end Parisi.OddExpansion.Proofs
