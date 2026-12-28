module
public import Parisi.PinCoefficients.Statements.Integration

namespace Parisi.PinCoefficients.Proofs

private lemma pinVec_inr_zero {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (B : Finset (Parisi.Torus d L)) (β : B → ℕ) :
    ∀ e, Parisi.PC.pinVec p B β (Sum.inr e) = 0 :=
  fun _ => rfl

private lemma pinVec_inl_zero {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (B : Finset (Parisi.Torus d L)) (β : B → ℕ) :
    ∀ x, x ∉ B → Parisi.PC.pinVec p B β (Sum.inl x) = 0 := by
  intro x hx
  simp [Parisi.PC.pinVec, hx]

private lemma likelihood_add_eq {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (B : Finset (Parisi.Torus d L)) (z a : Parisi.Noise (Parisi.Torus d L))
    (ha : ∀ x, x ∉ B → a (Sum.inl x) = 0) (hb : ∀ e, a (Sum.inr e) = 0) :
    Parisi.Spatial.likelihood p B (z + a) = Parisi.Spatial.likelihood p B z := by
  have hT : ∀ y, Parisi.Spatial.tiltField p B y (z + a) = Parisi.Spatial.tiltField p B y z := by
    intro y
    unfold Parisi.Spatial.tiltField
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [hb e]
  unfold Parisi.Spatial.likelihood
  refine Finset.prod_congr rfl fun y hy => ?_
  have hy' : y ∉ B := Finset.mem_compl.mp hy
  simp only [Pi.add_apply, ha y hy', hT y, add_zero]

private lemma incidentWeight_add_eq {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) (W : Parisi.Noise (Parisi.Torus d L) → ℝ)
    (hW : Parisi.Spatial.incidentWeight B W) (z a : Parisi.Noise (Parisi.Torus d L))
    (hb : ∀ e, a (Sum.inr e) = 0) :
    W (z + a) = W z := by
  refine hW.2 _ _ fun c hc => ?_
  rcases c with x | e
  · simp [Parisi.Spatial.incident] at hc
  · simp [hb e]

private def zeroPin {d : Parisi.Dim} {L : Parisi.Side} (B : Finset (Parisi.Torus d L))
    (z : Parisi.Noise (Parisi.Torus d L)) : Parisi.Noise (Parisi.Torus d L) :=
  fun c => match c with
    | Sum.inl x => if x ∈ B then 0 else z c
    | Sum.inr _ => z c

private noncomputable def numAux {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (i : Parisi.Spatial.System) (B : Finset (Parisi.Torus d L))
    (F : Parisi.Spin (Parisi.Torus d L) → ℝ) (z : Parisi.Noise (Parisi.Torus d L))
    (τ : Parisi.Spatial.Tree d L) (A : Finset (Parisi.Torus d L)) : ℝ :=
  let H := (Parisi.Spatial.auxSpin p (Parisi.torusK d L) (Parisi.Spatial.amp d L i B)).hamiltonian
    (z, τ)
  let neg := fun σ : Parisi.Spin (Parisi.Torus d L) => B.filter (fun x => σ x = false)
  (∑ σ, if neg σ = A then F σ * Real.exp (H σ) else 0) /
    (∑ σ, if neg σ = ∅ then Real.exp (H σ) else 0)

private lemma zeroPin_add_eq {d : Parisi.Dim} {L : Parisi.Side}
    (B : Finset (Parisi.Torus d L)) (z a : Parisi.Noise (Parisi.Torus d L))
    (ha : ∀ x, x ∉ B → a (Sum.inl x) = 0) (hb : ∀ e, a (Sum.inr e) = 0) :
    zeroPin B (z + a) = zeroPin B z := by
  funext c
  rcases c with x | e
  · by_cases hx : x ∈ B
    · simp [zeroPin, hx]
    · simp [zeroPin, hx, ha x hx]
  · simp [zeroPin, hb e]

private lemma numerator_move_eq {d : Parisi.Dim} {L : Parisi.Side} (p : Parisi.Parameters)
    (i : Parisi.Spatial.System) (B : Finset (Parisi.Torus d L))
    (F : Parisi.Spin (Parisi.Torus d L) → ℝ) (A : Finset (Parisi.Torus d L))
    (a : Parisi.Noise (Parisi.Torus d L))
    (ha : ∀ x, x ∉ B → a (Sum.inl x) = 0) (hb : ∀ e, a (Sum.inr e) = 0)
    (env : Parisi.Spatial.Env d L) :
    Parisi.Spatial.numerator p i B F (Parisi.PC.move a env) A =
      Parisi.Spatial.numerator p i B F env A := by
  show numAux p i B F (zeroPin B (env.1 + a)) env.2 A =
    numAux p i B F (zeroPin B env.1) env.2 A
  rw [zeroPin_add_eq B env.1 a ha hb]

public theorem PCInvariant : Parisi.PCInvariantStatement := by
  unfold Parisi.PCInvariantStatement
  intro hB p d L B W hW
  unfold Parisi.PCBasicStatement at hB
  unfold Parisi.PC.regular
  have hLik : Measurable (Parisi.Spatial.likelihood p B) := (hB p d L B).2.2.1
  have hNum : ∀ i F A, Measurable (fun e : Parisi.Spatial.Env d L =>
      Parisi.Spatial.numerator p i B F e A) :=
    fun i F A => ((hB p d L B).2.2.2.2 i F).1 A
  refine ⟨⟨?_, ?_⟩, fun i F A => ⟨?_, ?_⟩⟩
  · exact (hLik.comp measurable_fst).mul (hW.1.comp measurable_fst)
  · intro β e
    show Parisi.Spatial.likelihood p B (e.1 + Parisi.PC.pinVec p B β) *
        W (e.1 + Parisi.PC.pinVec p B β) = Parisi.Spatial.likelihood p B e.1 * W e.1
    rw [likelihood_add_eq p B e.1 _ (pinVec_inl_zero p B β) (pinVec_inr_zero p B β),
      incidentWeight_add_eq B W hW e.1 _ (pinVec_inr_zero p B β)]
  · exact hNum i F A
  · intro β e
    exact numerator_move_eq p i B F A (Parisi.PC.pinVec p B β) (pinVec_inl_zero p B β)
      (pinVec_inr_zero p B β) e

end Parisi.PinCoefficients.Proofs
