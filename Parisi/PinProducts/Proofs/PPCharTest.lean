module
public import Parisi.PinProducts.Statements.Observables

namespace Parisi.PinProducts.Proofs

private lemma measurable_spin_sign {d : Parisi.Dim} {L : Parisi.Side} (z : Parisi.Torus d L) :
    Measurable (fun σ : Parisi.Spin (Parisi.Torus d L) => Parisi.sign (σ z)) :=
  (measurable_of_countable Parisi.sign).comp (measurable_pi_apply z)

private lemma measurable_character {d : Parisi.Dim} {L : Parisi.Side}
    (A : Finset (Parisi.Torus d L)) :
    Measurable (fun σ : Parisi.Spin (Parisi.Torus d L) => Parisi.Spatial.character A σ) := by
  unfold Parisi.Spatial.character
  exact Finset.measurable_prod A (fun z _ => measurable_spin_sign z)

private lemma measurable_chars {d : Parisi.Dim} {L : Parisi.Side} {k : ℕ}
    (T : Fin k → Finset (Parisi.Torus d L)) (last : Finset (Parisi.Torus d L)) :
    Measurable (Parisi.PP.chars T last) := by
  unfold Parisi.PP.chars
  exact ((measurable_character last).comp (measurable_pi_apply k)).mul
    (Finset.measurable_prod Finset.univ
      (fun l _ => (measurable_character (T l)).comp (measurable_pi_apply l.val)))

private lemma measurable_uncurry_chars {d : Parisi.Dim} {L : Parisi.Side} {k : ℕ}
    (T : Fin k → Finset (Parisi.Torus d L)) (last : Finset (Parisi.Torus d L)) :
    Measurable (Function.uncurry (fun _ : Parisi.Noise (Parisi.Torus d L) =>
      Parisi.PP.chars T last)) :=
  (measurable_chars T last).comp measurable_snd

private lemma first_chars {d : Parisi.Dim} {L : Parisi.Side} {k : ℕ}
    (T : Fin k → Finset (Parisi.Torus d L)) (last : Finset (Parisi.Torus d L)) :
    Parisi.Spatial.First (k+1) (Parisi.PP.chars T last) := by
  unfold Parisi.Spatial.First
  intro σ τ h
  have h1 : σ k = τ k := h k (by omega)
  have h2 : ∀ l : Fin k, σ l.val = τ l.val := fun l => h l.val (by have := l.isLt; omega)
  simp only [Parisi.PP.chars, h1, h2]

private lemma abs_chars_fill {d : Parisi.Dim} {L : Parisi.Side} {k : ℕ}
    (T : Fin k → Finset (Parisi.Torus d L)) (last : Finset (Parisi.Torus d L))
    (hchar : ∀ A : Finset (Parisi.Torus d L), ∀ σ, |Parisi.Spatial.character A σ| = 1)
    (s : Fin (k+1) → Parisi.Spin (Parisi.Torus d L)) :
    |Parisi.PP.chars T last (Parisi.Spatial.fill (k+1) s)| = 1 := by
  simp only [Parisi.PP.chars, abs_mul, Finset.abs_prod, hchar, Finset.prod_const_one, mul_one]

private lemma envelope_chars {d : Parisi.Dim} {L : Parisi.Side} {k : ℕ}
    (T : Fin k → Finset (Parisi.Torus d L)) (last : Finset (Parisi.Torus d L))
    (hchar : ∀ A : Finset (Parisi.Torus d L), ∀ σ, |Parisi.Spatial.character A σ| = 1)
    (z : Parisi.Noise (Parisi.Torus d L)) :
    Parisi.Spatial.envelope (k+1) (fun _ => Parisi.PP.chars T last) z = 1 := by
  unfold Parisi.Spatial.envelope
  simp only [abs_chars_fill T last hchar, Finset.sup'_const]

public theorem PPCharTest : Parisi.PPCharTestStatement := by
  unfold Parisi.PPCharTestStatement
  intro d L k T last hchar F
  refine ⟨measurable_uncurry_chars T last, fun z => first_chars T last, ?_⟩
  funext z
  exact envelope_chars T last hchar z

end Parisi.PinProducts.Proofs
