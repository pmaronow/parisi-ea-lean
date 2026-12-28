module
public import Parisi.PinSeries.Statements.Comparison

namespace Parisi.PinSeries.Proofs

private theorem hits_nonneg_aux {d : Dim} {L : Side} (n k : ℕ) (B : Finset (Torus d L))
    (σ : Parisi.Spatial.Config d L) : 0 ≤ Parisi.Spatial.hits n k B σ := by
  unfold Parisi.Spatial.hits
  split_ifs <;> norm_num

private theorem psRead_zero_aux {d : Dim} {L : Side} (B : Finset (Torus d L))
    (U : Parisi.Spatial.Test d L) (G : Parisi.PsLaw d L) :
    Parisi.psRead B 0 U G = Parisi.psEval G U := by
  simp [Parisi.psRead]

private theorem psFactor_pin_aux (n : ℕ) (D : ℝ) :
    Parisi.psFactor n (n:ℝ) D = Parisi.psFactor n 0 D := by
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  unfold Parisi.psFactor
  rw [max_self, max_eq_left hn0]

public theorem PsOrdinaryRule : Parisi.PsOrdinaryRuleStatement := by
  intro hPin hSupp
  unfold Parisi.PsOrdinaryStatement
  intro d L I _ _ G M B D n U h0 hV hFirstU hNonnegU

  have c1 : Parisi.psCompare (Parisi.iid I).toMeasure (fun z => Parisi.psEval (G z) U) M
      (Parisi.psFactor n 0 D) := by
    have e : (fun z => Parisi.psEval (G z) U) = (fun z => Parisi.psRead B 0 U (G z)) :=
      funext fun z => (psRead_zero_aux B U (G z)).symm
    rw [e]
    exact hV U hFirstU hNonnegU 0 le_rfl

  have hVs : Parisi.Spatial.First n (fun σ => Parisi.Spatial.hits n 0 B σ * U σ) :=
    (hSupp d L n U hFirstU).2 B 0
  have hVn : ∀ σ, 0 ≤ Parisi.Spatial.hits n 0 B σ * U σ :=
    fun σ => mul_nonneg (hits_nonneg_aux n 0 B σ) (hNonnegU σ)
  have hkey : ∀ z, Parisi.psEval (Parisi.pinned (G z) B) U =
      Parisi.psRead B (n:ℝ) (fun σ => Parisi.Spatial.hits n 0 B σ * U σ) (G z) := by
    intro z
    unfold Parisi.psRead
    exact hPin d L (G z) B (h0 z) n U hFirstU
  have hfun : (fun z => Parisi.psEval (Parisi.pinned (G z) B) U) =
      (fun z => Parisi.psRead B (n:ℝ) (fun σ => Parisi.Spatial.hits n 0 B σ * U σ) (G z)) :=
    funext hkey
  have c2 : Parisi.psCompare (Parisi.iid I).toMeasure
      (fun z => Parisi.psEval (Parisi.pinned (G z) B) U) M (Parisi.psFactor n (n:ℝ) D) := by
    rw [hfun]
    exact hV _ hVs hVn (n:ℝ) (Nat.cast_nonneg n)
  rw [psFactor_pin_aux n D] at c2
  exact ⟨c1, c2⟩

end Parisi.PinSeries.Proofs
