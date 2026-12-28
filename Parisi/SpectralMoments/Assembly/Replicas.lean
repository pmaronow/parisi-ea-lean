module
public import Parisi.SpectralMoments.Statements.Replicas

public section
namespace Parisi
open Contracts Spatial MeasureTheory

theorem smLaw_of_atoms (hm : SmPairMapStatement) (he : SmPairEvalStatement)
    (ha : SmAtomStatement) (hs : SmIntegrateStatement) : SmLawStatement := by
  intro hr p d L haux i
  let G := (auxSpin p (torusK d L) (amp d L i ∅)).conditionPlus ∅
  let Q := fun ω => replicas (G ω)
  have hG : Measurable G := (haux.2.2.2.2.2.1 _ _ _).1
  have hQ : Measurable Q := (hr.1 (Spin (Torus d L))).1.comp hG
  let w := fun t => ∫ ω, smAtom (Q ω) t ∂ambient d L
  have hform (a b : ℕ) (hab : a ≠ b) (F : Vec d L → ℝ) :
      expect p i ∅ (fun σ => F (u σ a b)) = ∑ t, w t * F (smOverlap t) := by
    have hinner (ω : Env d L) :
        (∫ σ, F (u σ a b) ∂(Q ω).toMeasure) =
          ∑ t, smAtom (Q ω) t * F (smOverlap t) := by
      have pair := hm hr d L (G ω) a b hab
      exact (he d L (Q ω) a b pair.1 (hm hr d L (G ω) 0 1 Nat.zero_ne_one).1
        pair.2 F).2.2
    change (∫ ω, (∫ σ, F (u σ a b) ∂(Q ω).toMeasure) ∂ambient d L) = _
    simp only [hinner]
    exact (hs _ _ (ambient d L) (fun ω => smAtom (Q ω)) (ha d L Q hQ)
      (fun t => F (smOverlap t))).2.2
  refine ⟨w, fun t => integral_nonneg fun _ => measureReal_nonneg, ?_, hform⟩
  have _ : IsProbabilityMeasure (ambient d L) := by
    unfold ambient treeLaw Cascade.markedLaw
    infer_instance
  have h := hform 0 1 Nat.zero_ne_one (fun _ => 1)
  simpa [expect, markedAverage] using h.symm

end Parisi
