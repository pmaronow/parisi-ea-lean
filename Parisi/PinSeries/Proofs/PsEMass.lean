module
public import Parisi.PinSeries.Statements.Expansion

namespace Parisi.PinSeries.Proofs

private lemma fill_mem_iff {d : Parisi.Dim} {L : Parisi.Side} {n : ℕ}
    (B : Finset (Parisi.Torus d L)) (v : Fin n → Parisi.Spin (Parisi.Torus d L)) :
    (∀ i < n, Parisi.Spatial.fill n v i ∈ Parisi.pinEvent B) ↔
      ∀ j : Fin n, v j ∈ Parisi.pinEvent B := by
  constructor
  · intro h j
    have hj : (j : ℕ) < n := j.isLt
    have h' := h j.val hj
    have hfin : Parisi.Spatial.fill n v j.val = v j := by
      dsimp only [Parisi.Spatial.fill]
      simp only [hj, Fin.eta, ↓reduceDIte]
    rwa [hfin] at h'
  · intro h i hi
    have hfin : Parisi.Spatial.fill n v i = v ⟨i, hi⟩ := by
      dsimp only [Parisi.Spatial.fill]
      simp only [hi, ↓reduceDIte]
    rw [hfin]
    exact h ⟨i, hi⟩

private lemma hits_fill_of_pinned {d : Parisi.Dim} {L : Parisi.Side} (n : ℕ)
    (B : Finset (Parisi.Torus d L)) (v : Fin n → Parisi.Spin (Parisi.Torus d L))
    (hP : ∀ j, v j ∈ Parisi.pinEvent B) :
    Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n v) = 1 := by
  dsimp only [Parisi.Spatial.hits]
  have hc : (∀ i < n, Parisi.Spatial.fill n v i ∈ Parisi.pinEvent B) ∧
      (∀ j < 0, Parisi.Spatial.fill n v (n + j) ∉ Parisi.pinEvent B) :=
    ⟨(fill_mem_iff B v).2 hP, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  simp only [eq_true hc, ↓reduceIte]

private lemma hits_fill_of_not {d : Parisi.Dim} {L : Parisi.Side} (n : ℕ)
    (B : Finset (Parisi.Torus d L)) (v : Fin n → Parisi.Spin (Parisi.Torus d L))
    (j : Fin n) (hj : v j ∉ Parisi.pinEvent B) :
    Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n v) = 0 := by
  dsimp only [Parisi.Spatial.hits]
  have hnc : ¬ ((∀ i < n, Parisi.Spatial.fill n v i ∈ Parisi.pinEvent B) ∧
      (∀ j < 0, Parisi.Spatial.fill n v (n + j) ∉ Parisi.pinEvent B)) :=
    fun h => hj (((fill_mem_iff B v).1 h.1) j)
  simp only [hnc, ↓reduceIte]

public theorem PsEMass : Parisi.PsEMassStatement := by
  intro d L G H B a h n v
  by_cases hP : ∀ j, v j ∈ Parisi.pinEvent B
  · have hG : ∀ j, G.toMeasure.real {v j} = a * H.toMeasure.real {v j} := by
      intro j
      have hj := h (v j)
      simp only [hP j, ↓reduceIte] at hj
      exact hj
    rw [hits_fill_of_pinned n B v hP, one_mul]
    simp only [hG, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · rw [not_forall] at hP
    obtain ⟨j, hj⟩ := hP
    have h0 : 0 = a * H.toMeasure.real {v j} := by
      have hjj := h (v j)
      simp only [hj, ↓reduceIte] at hjj
      linarith
    have hn : n ≠ 0 := by
      rintro rfl
      exact j.elim0
    rw [hits_fill_of_not n B v j hj, zero_mul]
    rcases mul_eq_zero.1 h0.symm with ha | hH
    · rw [ha, zero_pow hn, zero_mul]
    · have hprod : ∏ i, H.toMeasure.real {v i} = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hH
      rw [hprod, mul_zero]

end Parisi.PinSeries.Proofs
