module
public import Parisi.PinSeries.Statements.Expansion

open MeasureTheory Set
open scoped Classical
open Parisi Parisi.Spatial

namespace Parisi.PinSeries.Proofs

variable {d : Dim} {L : Side}

private theorem fill_sample_eq_aux (n : ℕ) (σ : ℕ → Spin (Torus d L)) (i : ℕ) (hi : i < n) :
    Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ))) i = σ i := by
  simp [Parisi.Spatial.fill, sampleAt, hi]

private theorem hits_zero_congr_aux (n : ℕ) (B : Finset (Torus d L)) (σ τ : ℕ → Spin (Torus d L))
    (h : ∀ i < n, σ i = τ i) :
    Parisi.Spatial.hits n 0 B σ = Parisi.Spatial.hits n 0 B τ := by
  have hz : (∀ j, j < 0 → τ (n + j) ∉ pinEvent B) = True :=
    eq_true fun j hj => absurd hj (Nat.not_lt_zero j)
  have hz' : (∀ j, j < 0 → σ (n + j) ∉ pinEvent B) = True :=
    eq_true fun j hj => absurd hj (Nat.not_lt_zero j)
  have key : (∀ j < n, σ j ∈ pinEvent B) ↔ (∀ j < n, τ j ∈ pinEvent B) :=
    ⟨fun hs j hj => by rw [← h j hj]; exact hs j hj,
     fun ht j hj => by rw [h j hj]; exact ht j hj⟩
  simp only [Parisi.Spatial.hits, hz, hz', and_true]
  exact if_congr key rfl rfl

private theorem hits_split_aux (n k : ℕ) (B : Finset (Torus d L)) (σ : ℕ → Spin (Torus d L)) :
    Parisi.Spatial.hits n k B σ =
      Parisi.Spatial.hits n 0 B σ * psEMisses B (sampleAt σ (fun j : Fin k => n + (j : ℕ))) := by
  have hz : (∀ j, j < 0 → σ (n + j) ∉ pinEvent B) = True :=
    eq_true fun j hj => absurd hj (Nat.not_lt_zero j)
  simp only [Parisi.Spatial.hits, psEMisses, hz, and_true]
  by_cases hA : ∀ j < n, σ j ∈ pinEvent B
  · have hA' : (∀ j < n, σ j ∈ pinEvent B) = True := eq_true hA
    by_cases hB : ∀ j < k, σ (n + j) ∉ pinEvent B
    · have hB' : (∀ j < k, σ (n + j) ∉ pinEvent B) = True := eq_true hB
      have hC : (∀ j : Fin k, sampleAt σ (fun j : Fin k => n + (j : ℕ)) j ∉ pinEvent B) = True :=
        eq_true fun j => hB j j.isLt
      simp [hA', hB', hC]
    · have hB' : (∀ j < k, σ (n + j) ∉ pinEvent B) = False := eq_false hB
      have hC : (∀ j : Fin k, sampleAt σ (fun j : Fin k => n + (j : ℕ)) j ∉ pinEvent B) = False :=
        eq_false fun h => hB (fun j hj => h ⟨j, hj⟩)
      simp [hA', hB', hC]
  · have hA' : (∀ j < n, σ j ∈ pinEvent B) = False := eq_false hA
    simp [hA']

public theorem PsEBlocks : Parisi.PsEBlocksStatement := by
  intro hRep d L G B n k U hFirst
  dsimp only
  intro hU hM hR
  have hdisj : Disjoint (Set.range (fun j : Fin n => (j : ℕ)))
      (Set.range (fun j : Fin k => n + (j : ℕ))) := by
    rw [Set.disjoint_left]
    rintro a ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : (i : ℕ) = a := hi
    have hj' : n + (j : ℕ) = a := hj
    have hlt := i.isLt
    omega
  have hF : ∀ σ : ℕ → Spin (Torus d L),
      Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ)))) *
        U (Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ)))) =
      Parisi.Spatial.hits n 0 B σ * U σ := by
    intro σ
    have hfill : ∀ i < n, Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ))) i = σ i :=
      fun i hi => fill_sample_eq_aux n σ i hi
    rw [hits_zero_congr_aux n B _ σ hfill, hFirst _ σ hfill]
  have hIntF : Integrable (fun σ : ℕ → Spin (Torus d L) =>
      Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ)))) *
        U (Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ))))) (replicas G).toMeasure := by
    have heq : (fun σ : ℕ → Spin (Torus d L) =>
        Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ)))) *
          U (Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ))))) =
        (fun σ : ℕ → Spin (Torus d L) => Parisi.Spatial.hits n 0 B σ * U σ) :=
      funext hF
    rw [heq]
    exact hU
  have hcl := hRep.2.1 (Spin (Torus d L)) G n k (fun j : Fin n => (j : ℕ))
    (fun j : Fin k => n + (j : ℕ)) hdisj
    (fun v => Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n v) * U (Parisi.Spatial.fill n v))
    (fun w => psEMisses B w) hIntF hM
  have hmain : psEval G (fun σ => Parisi.Spatial.hits n k B σ * U σ) =
      replicaEval G (fun j : Fin n => (j : ℕ))
        (fun v => Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n v) * U (Parisi.Spatial.fill n v)) *
      replicaEval G (fun j : Fin k => n + (j : ℕ)) (psEMisses B) := by
    calc psEval G (fun σ => Parisi.Spatial.hits n k B σ * U σ)
        = ∫ σ, (fun v => Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n v) * U (Parisi.Spatial.fill n v))
            (sampleAt σ (fun j : Fin n => (j : ℕ))) *
            (fun w => psEMisses B w) (sampleAt σ (fun j : Fin k => n + (j : ℕ)))
            ∂(replicas G).toMeasure := by
          unfold psEval
          congr 1
          funext σ
          show Parisi.Spatial.hits n k B σ * U σ =
            (Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ)))) *
              U (Parisi.Spatial.fill n (sampleAt σ (fun j : Fin n => (j : ℕ))))) *
            psEMisses B (sampleAt σ (fun j : Fin k => n + (j : ℕ)))
          rw [hF σ, hits_split_aux n k B σ]
          ring
      _ = _ := hcl
  have hE : replicaEval G (fun j : Fin n => (j : ℕ))
      (fun v => Parisi.Spatial.hits n 0 B (Parisi.Spatial.fill n v) * U (Parisi.Spatial.fill n v)) =
      psEval G (fun σ => Parisi.Spatial.hits n 0 B σ * U σ) := by
    unfold replicaEval psEval
    congr 1
    funext σ
    exact hF σ
  rw [hmain, hE, hR]
  exact mul_comm _ _

end Parisi.PinSeries.Proofs
