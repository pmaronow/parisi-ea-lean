module
public import Parisi.Concentration.Statements.Entropy
public import Parisi.Vendor.LSI.FormalizeSampling.Foundations.BakryEmeryGeneralPi

namespace Parisi.Concentration.Proofs

private theorem shift_convexOn_gaussPotentialPi {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    (h : ConvexOn ℝ Set.univ fun z => V z - Parisi.Local.sqNorm z / 2) :
    ConvexOn ℝ Set.univ fun x => V x - FormalizeSampling.ProximalSharpPi.gaussPotentialPi 1 x := by
  have hfun : (fun x => V x - FormalizeSampling.ProximalSharpPi.gaussPotentialPi 1 x)
      = fun z => V z - Parisi.Local.sqNorm z / 2 := by
    funext x
    simp only [FormalizeSampling.ProximalSharpPi.gaussPotentialPi_apply, one_mul,
      Parisi.Local.sqNorm]
  rw [hfun]
  exact h

public theorem ConcLSI : Parisi.ConcLSIStatement := by
  unfold Parisi.ConcLSIStatement
  intro n Q V hQ g hdiff hbdd hK hpos _hint
  unfold Parisi.concPrepared at hQ
  obtain ⟨hconv0, _hint0, _hZ, hlaw⟩ := hQ
  have hL := FormalizeSampling.BakryEmeryGeneralPi.functionalLSIPi_targetPi_of_convexOn
    (d := n) (f := V) (α := 1) one_pos (shift_convexOn_gaussPotentialPi hconv0)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |g x| ≤ M := hbdd
  obtain ⟨K, hKb⟩ := hK
  obtain ⟨c, hc, hcg⟩ := hpos
  have hcls : FormalizeSampling.LogSobolevPi.LSIClassPi g := by
    unfold FormalizeSampling.LogSobolevPi.LSIClassPi
    exact ⟨hdiff, ⟨M, hM⟩, ⟨K, hKb⟩, c, hc, hcg⟩
  have hT := hL g hcls
  have hEq : Q.toMeasure = FormalizeSampling.ProximalPi.targetPi V := hlaw
  have h1 : (1 : ℝ) / 1 = 1 := by norm_num
  rw [h1, mul_one] at hT
  show FormalizeSampling.LogSobolev.ent Q.toMeasure (fun x => g x ^ 2)
      ≤ 2 * ∫ x, FormalizeSampling.LogSobolevPi.gradSq g x ∂Q.toMeasure
  rw [hEq]
  exact hT

end Parisi.Concentration.Proofs
