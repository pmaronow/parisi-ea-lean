module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

private theorem abs_sign_mul_le (a b : Bool) :
    |Parisi.sign a * Parisi.sign b| ≤ 1 := by
  cases a <;> cases b <;> simp [Parisi.sign]

private theorem edgeSign_abs_le {V : Type} (σ : Parisi.Spin V) (e : Parisi.Edge V) :
    |Parisi.edgeSign σ e| ≤ 1 := by
  unfold Parisi.edgeSign
  generalize e.val = s
  induction s using Sym2.ind
  next x y =>
    simp only [Sym2.lift_mk]
    exact abs_sign_mul_le _ _

private theorem edgeEntry_mem {V : Type} (K : Parisi.Profile V) (c : ℝ)
    (hK : ∀ x y, 0 ≤ K x y ∧ K x y ≤ c) (e : Parisi.Edge V) :
    0 ≤ Parisi.edgeEntry K e ∧ Parisi.edgeEntry K e ≤ c := by
  unfold Parisi.edgeEntry
  generalize e.val = s
  induction s using Sym2.ind
  next x y =>
    simp only [Sym2.lift_mk]
    obtain ⟨h1, h2⟩ := hK x y
    obtain ⟨h3, h4⟩ := hK y x
    constructor <;> linarith

private theorem torusK_mem {d : Parisi.Dim} {L : Parisi.Side} (x y : Parisi.Torus d L) :
    0 ≤ Parisi.torusK d L x y ∧ Parisi.torusK d L x y ≤ (2 * (d.val : ℝ))⁻¹ := by
  unfold Parisi.torusK
  split_ifs
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨le_rfl, by positivity⟩

public theorem PCMomSize : Parisi.PCMomSizeStatement := by
  unfold Parisi.PCMomSizeStatement
  intro p d L A σ c
  have ht : 0 ≤ p.t := p.ht.le
  have hB : 0 ≤ (2 * (d.val : ℝ))⁻¹ := by positivity
  have hbound : 4 * p.t / (2 * (d.val : ℝ)) = p.t * (2 * (d.val : ℝ))⁻¹ * 4 := by ring
  rw [hbound]
  cases c with
  | inl x =>
    have h0 : Parisi.PC.Mom.deltaVec p A σ (Sum.inl x) = 0 := rfl
    have h4 : 0 ≤ p.t * (2 * (d.val : ℝ))⁻¹ * 4 :=
      mul_nonneg (mul_nonneg ht hB) (by norm_num)
    rw [h0]
    nlinarith
  | inr e =>
    have hE := edgeEntry_mem (Parisi.torusK d L) ((2 * (d.val : ℝ))⁻¹) torusK_mem e
    have hamp : Parisi.PC.Mom.deltaVec p A σ (Sum.inr e) =
        Real.sqrt (p.t * Parisi.edgeEntry (Parisi.torusK d L) e) *
          (Parisi.edgeSign (Parisi.PC.Mom.flip A σ) e - Parisi.edgeSign σ e) := rfl
    have h1 := abs_le.mp (edgeSign_abs_le (Parisi.PC.Mom.flip A σ) e)
    have h2 := abs_le.mp (edgeSign_abs_le σ e)
    have hdiff : (Parisi.edgeSign (Parisi.PC.Mom.flip A σ) e - Parisi.edgeSign σ e) ^ 2 ≤ 4 := by
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    have hpE : p.t * Parisi.edgeEntry (Parisi.torusK d L) e ≤ p.t * (2 * (d.val : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left hE.2 ht
    rw [hamp, mul_pow, Real.sq_sqrt (mul_nonneg ht hE.1)]
    exact mul_le_mul hpE hdiff (sq_nonneg _) (mul_nonneg ht hB)

end Parisi.PinCoefficients.Proofs
