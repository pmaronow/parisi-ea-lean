module
public import Parisi.PinSeries.Statements.Finite

namespace Parisi.PinSeries.Proofs

open Parisi Parisi.Spatial
open scoped Classical

private def pszFac {S : Type} {n : ℕ} (P G : S → ℝ) (m : ℕ) (v : Fin n → S) (j : Fin n) : ℝ :=
  if (j : ℕ) < m then P (v j) else G (v j)

private def pszHyb {S : Type} [Fintype S] {n : ℕ} (U : (Fin n → S) → ℝ) (P G : S → ℝ)
    (m : ℕ) : ℝ :=
  ∑ v : Fin n → S, U v * ∏ j : Fin n, pszFac P G m v j

private lemma pszSplit {n : ℕ} (k : Fin n) (F : Fin n → ℝ) :
    ∏ j, F j = F k * ∏ j ∈ Finset.univ.erase k, F j :=
  (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ k)).symm

private lemma pszFac_succ_self {S : Type} {n : ℕ} (P G : S → ℝ) (k : Fin n) (v : Fin n → S) :
    pszFac P G (k.val + 1) v k = P (v k) := by
  unfold pszFac
  have h : (k : ℕ) < k.val + 1 := Nat.lt_add_one _
  simp only [h, ↓reduceIte]

private lemma pszFac_self {S : Type} {n : ℕ} (P G : S → ℝ) (k : Fin n) (v : Fin n → S) :
    pszFac P G k.val v k = G (v k) := by
  unfold pszFac
  simp only [lt_irrefl, ↓reduceIte]

private lemma pszFac_ne {S : Type} {n : ℕ} (P G : S → ℝ) (k : Fin n) (v : Fin n → S)
    (j : Fin n) (hj : j ≠ k) :
    pszFac P G (k.val + 1) v j = pszFac P G k.val v j := by
  have hjk : (j : ℕ) ≠ k.val := fun h => hj (Fin.ext h)
  unfold pszFac
  by_cases h : (j : ℕ) < k.val
  · have h2 : (j : ℕ) < k.val + 1 := by omega
    simp only [h, h2, ↓reduceIte]
  · have h2 : ¬ ((j : ℕ) < k.val + 1) := by omega
    simp only [h, h2, ↓reduceIte]

private lemma pszFac_full {S : Type} {n : ℕ} (P G : S → ℝ) (v : Fin n → S) :
    ∏ j, pszFac P G n v j = ∏ j, P (v j) :=
  Finset.prod_congr rfl fun j _ => by
    unfold pszFac
    have h : (j : ℕ) < n := j.isLt
    simp only [h, ↓reduceIte]

private lemma pszFac_zero {S : Type} {n : ℕ} (P G : S → ℝ) (v : Fin n → S) :
    ∏ j, pszFac P G 0 v j = ∏ j, G (v j) :=
  Finset.prod_congr rfl fun j _ => by
    unfold pszFac
    have h : ¬ ((j : ℕ) < 0) := Nat.not_lt_zero _
    simp only [h, ↓reduceIte]

private lemma pszSymm_self {S : Type} {n : ℕ} (k : Fin n) (σ : S)
    (w : {j : Fin n // j ≠ k} → S) :
    (Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w) k = σ :=
  congrArg Prod.fst (Equiv.apply_symm_apply (Equiv.piSplitAt k (fun _ : Fin n => S)) (σ, w))

private lemma pszSymm_ne {S : Type} {n : ℕ} (k : Fin n) (σ : S)
    (w : {j : Fin n // j ≠ k} → S) (j : Fin n) (hj : j ≠ k) :
    (Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w) j = w ⟨j, hj⟩ :=
  congrFun (congrArg Prod.snd (Equiv.apply_symm_apply (Equiv.piSplitAt k (fun _ : Fin n => S)) (σ, w)))
    ⟨j, hj⟩

private lemma pszKey {S : Type} [Fintype S] {n : ℕ} (k : Fin n) (E : S → S → Prop) (P G : S → ℝ)
    (hone : ∀ f : S → ℝ, (∀ σ τ, E σ τ → f σ = f τ) → ∑ σ, P σ * f σ = ∑ σ, G σ * f σ)
    (Ψ : (Fin n → S) → ℝ)
    (hΨ : ∀ (w : {j : Fin n // j ≠ k} → S) (σ τ : S), E σ τ →
      Ψ ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w)) =
        Ψ ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (τ, w))) :
    ∑ v, Ψ v * P (v k) = ∑ v, Ψ v * G (v k) := by
  have expand : ∀ g : S → ℝ, ∑ v, Ψ v * g (v k) =
      ∑ w : {j : Fin n // j ≠ k} → S, ∑ σ : S,
        g σ * Ψ ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w)) := by
    intro g
    calc ∑ v, Ψ v * g (v k)
        = ∑ p : S × ({j : Fin n // j ≠ k} → S),
            Ψ ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm p) *
              g ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm p k) :=
          Fintype.sum_equiv (Equiv.piSplitAt k (fun _ : Fin n => S)) _ _
            (fun v => by rw [Equiv.symm_apply_apply])
      _ = ∑ σ : S, ∑ w : {j : Fin n // j ≠ k} → S,
            Ψ ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w)) * g σ := by
          rw [Fintype.sum_prod_type]
          simp only [pszSymm_self]
      _ = ∑ w : {j : Fin n // j ≠ k} → S, ∑ σ : S,
            Ψ ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w)) * g σ := Finset.sum_comm
      _ = ∑ w : {j : Fin n // j ≠ k} → S, ∑ σ : S,
            g σ * Ψ ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w)) :=
          Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun σ _ => mul_comm _ _
  rw [expand P, expand G]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact hone (fun σ => Ψ ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w)))
    (fun σ τ h => hΨ w σ τ h)

private lemma pszFill_agree {d : Dim} {L : Side} {n : ℕ} (k : Fin n) (σ τ : Spin (Torus d L))
    (w : {j : Fin n // j ≠ k} → Spin (Torus d L)) (B : Finset (Torus d L))
    (hστ : ∀ x ∉ B, σ x = τ x) :
    ∀ i < n, ∀ x ∈ Bᶜ,
      fill n ((Equiv.piSplitAt k (fun _ : Fin n => Spin (Torus d L))).symm (σ, w)) i x =
        fill n ((Equiv.piSplitAt k (fun _ : Fin n => Spin (Torus d L))).symm (τ, w)) i x := by
  intro i hi x hx
  have hxB : x ∉ B := Finset.mem_compl.mp hx
  unfold fill
  simp only [hi, ↓reduceDIte]
  by_cases hk : (⟨i, hi⟩ : Fin n) = k
  · rw [hk, pszSymm_self, pszSymm_self]
    exact hστ x hxB
  · rw [pszSymm_ne k σ w ⟨i, hi⟩ hk, pszSymm_ne k τ w ⟨i, hi⟩ hk]

private lemma pszStep {S : Type} [Fintype S] {n : ℕ} (k : Fin n) (E : S → S → Prop)
    (P G : S → ℝ)
    (hone : ∀ f : S → ℝ, (∀ σ τ, E σ τ → f σ = f τ) → ∑ σ, P σ * f σ = ∑ σ, G σ * f σ)
    (U : (Fin n → S) → ℝ)
    (hU : ∀ (w : {j : Fin n // j ≠ k} → S) (σ τ : S), E σ τ →
      U ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w)) =
        U ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (τ, w))) :
    pszHyb U P G (k.val + 1) = pszHyb U P G k.val := by
  unfold pszHyb
  have hdec1 : ∀ v : Fin n → S, U v * ∏ j, pszFac P G (k.val + 1) v j =
      (U v * ∏ j ∈ Finset.univ.erase k, pszFac P G k.val v j) * P (v k) := by
    intro v
    have hprod : ∏ j ∈ Finset.univ.erase k, pszFac P G (k.val + 1) v j =
        ∏ j ∈ Finset.univ.erase k, pszFac P G k.val v j :=
      Finset.prod_congr rfl fun j hj => pszFac_ne P G k v j (Finset.ne_of_mem_erase hj)
    rw [pszSplit k (pszFac P G (k.val + 1) v), pszFac_succ_self, hprod]
    ring
  have hdec0 : ∀ v : Fin n → S, U v * ∏ j, pszFac P G k.val v j =
      (U v * ∏ j ∈ Finset.univ.erase k, pszFac P G k.val v j) * G (v k) := by
    intro v
    rw [pszSplit k (pszFac P G k.val v), pszFac_self]
    ring
  simp only [hdec1, hdec0]
  refine pszKey k E P G hone (fun v => U v * ∏ j ∈ Finset.univ.erase k, pszFac P G k.val v j) ?_
  intro w σ τ hστ
  have hfac : ∀ j ∈ Finset.univ.erase k,
      pszFac P G k.val ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (σ, w)) j =
        pszFac P G k.val ((Equiv.piSplitAt k (fun _ : Fin n => S)).symm (τ, w)) j := by
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    unfold pszFac
    rw [pszSymm_ne k σ w j hjk, pszSymm_ne k τ w j hjk]
  rw [hU w σ τ hστ]
  congr 1
  exact Finset.prod_congr rfl hfac

public theorem PsZeroReplica : Parisi.PsZeroReplicaStatement := by
  unfold Parisi.PsZeroReplicaStatement
  intro hTuple d L B G hOne n U hU
  obtain ⟨hFirst, -, hAt⟩ : Parisi.Spatial.First n U ∧ (∀ σ, 0 ≤ U σ) ∧
      Parisi.Spatial.AtSites n Bᶜ U := hU
  rw [hTuple d L n U hFirst (pinned G B), hTuple d L n U hFirst G]
  have hmono : ∀ m, m ≤ n →
      pszHyb (fun v => U (Parisi.Spatial.fill n v))
          (fun σ => (pinned G B).toMeasure.real {σ}) (fun σ => G.toMeasure.real {σ}) m =
        pszHyb (fun v => U (Parisi.Spatial.fill n v))
          (fun σ => (pinned G B).toMeasure.real {σ}) (fun σ => G.toMeasure.real {σ}) 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hmn : m < n := hm
      have hs := pszStep (⟨m, hmn⟩ : Fin n) (fun σ τ => ∀ x ∉ B, σ x = τ x)
        (fun σ => (pinned G B).toMeasure.real {σ}) (fun σ => G.toMeasure.real {σ})
        hOne (fun v => U (Parisi.Spatial.fill n v))
        (fun w σ τ hστ => hAt _ _ (fun i hi x hx =>
          pszFill_agree ⟨m, hmn⟩ σ τ w B hστ i hi x hx))
      exact hs.trans (ih (by omega))
  have hm := hmono n le_rfl
  unfold pszHyb at hm
  simp only [pszFac_full, pszFac_zero] at hm
  exact hm

end Parisi.PinSeries.Proofs
