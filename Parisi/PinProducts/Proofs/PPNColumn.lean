module
public import Parisi.PinProducts.Statements.Numerator

namespace Parisi.PinProducts.Proofs

open Parisi

private lemma force_empty_eq {d : Dim} {L : Side} (B : Finset (Torus d L))
    (σ : Spin (Torus d L)) (hσ : σ ∈ pinEvent B) :
    PP.force B ∅ σ = σ := by
  have hp : ∀ x ∈ B, σ x = true := hσ
  funext x
  by_cases hx : x ∈ B
  · simp [PP.force, hx, hp x hx]
  · simp [PP.force, hx]

private lemma edgeSign_congr {V : Type} (σ τ : Spin V) (e : Parisi.Edge V)
    (h : ∀ x ∈ e.val, σ x = τ x) : edgeSign σ e = edgeSign τ e := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | h x y =>
    have hx : σ x = τ x := h x (Sym2.mem_mk_left x y)
    have hy : σ y = τ y := h y (Sym2.mem_mk_right x y)
    simp only [edgeSign, Sym2.lift_mk, hx, hy]

public theorem PPNColumn : Parisi.PPNColumnStatement := by
  intro p d L B hinc z A σ hσ c
  have hF : PP.force B ∅ σ = σ := force_empty_eq B σ hσ
  cases c with
  | inl x =>
    have hnot : Sum.inl x ∉ Spatial.incident B := by simp [Spatial.incident]
    have hd : PP.delta B A σ (Sum.inl x) = 0 := by simp [PP.delta, hnot]
    rw [hd, zero_mul]
    by_cases hx : x ∈ B
    · have hz : PP.zeroPins B z (Sum.inl x) = 0 := by simp [PP.zeroPins, hx]
      rw [hz, mul_zero, zero_mul]
    · have hf : feature (PP.force B A σ) (Sum.inl x) = feature σ (Sum.inl x) := by
        simp [feature, PP.force, hx]
      rw [hf, sub_self, mul_zero]
  | inr e =>
    by_cases he : Sum.inr e ∈ Spatial.incident B
    · have ha := hinc (Sum.inr e) he
      have hd : PP.delta B A σ (Sum.inr e) =
          feature (PP.force B A σ) (Sum.inr e) - feature σ (Sum.inr e) := by
        simp only [PP.delta, he, ↓reduceIte, hF]
      have hz : PP.zeroPins B z (Sum.inr e) = z (Sum.inr e) := rfl
      rw [hd, ha, hz]
      ring
    · have hd : PP.delta B A σ (Sum.inr e) = 0 := by simp [PP.delta, he]
      rw [hd, zero_mul]
      by_cases hpos : 0 < edgeEntry (torusK d L) e
      · have hout : ∀ x ∈ e.val, x ∉ B := fun x hx hxB => he (by
          simp only [Spatial.incident, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpos, x, hxB, hx⟩)
        have hfe : feature (PP.force B A σ) (Sum.inr e) = feature σ (Sum.inr e) := by
          show edgeSign (PP.force B A σ) e = edgeSign σ e
          apply edgeSign_congr
          intro x hx
          simp [PP.force, hout x hx]
        rw [hfe, sub_self, mul_zero]
      · have hle : edgeEntry (torusK d L) e ≤ 0 := not_lt.mp hpos
        have hamp : amplitudes p (torusK d L) (Sum.inr e) = 0 := by
          show Real.sqrt (p.t * edgeEntry (torusK d L) e) = 0
          exact Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos p.ht.le hle)
        rw [hamp, zero_mul, zero_mul]

end Parisi.PinProducts.Proofs
