module
public import Parisi.SpectralMoments.Statements.Moments

namespace Parisi.SpectralMoments.Proofs

open Parisi Parisi.Spatial

private lemma smMean_weighted {d : Dim} {L : Side} (w : SmPair d L → ℝ)
    (g : SmPair d L → Torus d L → ℝ) :
    mean (fun x => ∑ t, w t * g t x) = ∑ t, w t * mean (fun x => g t x) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma smNormSq_eq {p : Parameters} {d : Dim} {L : Side} {i : System}
    (w : SmPair d L → ℝ)
    (hw : ∀ a b : ℕ, a ≠ b → ∀ G : Vec d L → ℝ,
      expect p i ∅ (fun σ => G (u σ a b)) = ∑ t, w t * G (smOverlap t))
    (a b : ℕ) (hab : a ≠ b) (F : Vec d L → Vec d L) :
    normSq p i (fun σ => F (u σ a b)) =
      ∑ t, w t * mean (fun x => F (smOverlap t) x ^ 2) := by
  calc normSq p i (fun σ => F (u σ a b))
      = mean (fun x => ∑ t, w t * F (smOverlap t) x ^ 2) := by
        unfold normSq
        congr 1
        funext x
        exact hw a b hab (fun v => F v x ^ 2)
    _ = ∑ t, w t * mean (fun x => F (smOverlap t) x ^ 2) :=
        smMean_weighted w (fun t x => F (smOverlap t) x ^ 2)

private lemma smEval_eq {p : Parameters} {d : Dim} {L : Side} {i : System}
    (w : SmPair d L → ℝ)
    (hw : ∀ a b : ℕ, a ≠ b → ∀ G : Vec d L → ℝ,
      expect p i ∅ (fun σ => G (u σ a b)) = ∑ t, w t * G (smOverlap t))
    (F : Vec d L → Vec d L) :
    smEval p i (fun v => mean (fun x => F v x ^ 2)) =
      ∑ t, w t * mean (fun x => F (smOverlap t) x ^ 2) :=
  hw 0 1 Nat.zero_ne_one (fun v => mean (fun x => F v x ^ 2))

public theorem SmSpatialMean : Parisi.SmSpatialMeanStatement := by
  intro p d L i hfin a b hab F
  obtain ⟨w, _, _, hw⟩ := hfin
  exact (smNormSq_eq w hw a b hab F).trans (smEval_eq w hw F).symm

end Parisi.SpectralMoments.Proofs
