module
public import Parisi.Regression.Statements.Branch

namespace Parisi.Regression.Proofs

open MeasureTheory

public theorem RegResidualWord : Parisi.RegResidualWordStatement := by
  intro p C s n F ω l hres
  funext x
  unfold Parisi.regAfter
  have key : ∀ z : s.U → ℝ,
      Parisi.regBranchMark p s F ω l (Parisi.regNewMap p s (x, z)) =
        Parisi.regCenterTest p s F x.2 *
          (if l then Parisi.regWord n
            (fun a => Parisi.regProduct ω a (Parisi.regJ p s x.1 z) x.2) else 1) :=
    fun z => rfl
  have hI : Parisi.regIntegrated p s F ω l x =
      Parisi.regCenterTest p s F x.2 *
        (if l then Parisi.regWord n (fun a => Complex.exp (Parisi.regZ p s ω a x)) else 1) :=
    rfl
  rw [hI]
  simp_rw [key]
  rw [integral_const_mul]
  congr 1
  cases l
  · simp
  · simp only [↓reduceIte, Parisi.regWord]
    have hint : ∀ a : ℕ,
        Integrable (fun z : s.U → ℝ => Parisi.regProduct ω a (Parisi.regJ p s x.1 z) x.2)
          (Parisi.iid s.U).toMeasure ∧
        (∫ z, Parisi.regProduct ω a (Parisi.regJ p s x.1 z) x.2 ∂(Parisi.iid s.U).toMeasure) =
          Complex.exp (Parisi.regZ p s ω a x) :=
      fun a => hres ω a x
    have hS : Integrable
        (fun z : s.U → ℝ => ∑ j ∈ Finset.Ico 1 n, Parisi.regProduct ω j (Parisi.regJ p s x.1 z) x.2)
        (Parisi.iid s.U).toMeasure :=
      integrable_finsetSum _ (fun j _ => (hint j).1)
    have hT : Integrable
        (fun z : s.U → ℝ => (n : ℂ) * Parisi.regProduct ω n (Parisi.regJ p s x.1 z) x.2)
        (Parisi.iid s.U).toMeasure :=
      (hint n).1.const_mul _
    have hsum : (∫ z, ∑ j ∈ Finset.Ico 1 n, Parisi.regProduct ω j (Parisi.regJ p s x.1 z) x.2
        ∂(Parisi.iid s.U).toMeasure) =
        ∑ j ∈ Finset.Ico 1 n, Complex.exp (Parisi.regZ p s ω j x) := by
      rw [integral_finsetSum _ (fun j _ => (hint j).1)]
      exact Finset.sum_congr rfl (fun j _ => (hint j).2)
    rw [integral_sub hS hT, integral_const_mul, hsum, (hint n).2]

end Parisi.Regression.Proofs
