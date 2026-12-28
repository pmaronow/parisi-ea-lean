module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private lemma disc_of_quad (a P c : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * (t * t) + 2 * P * t + c) : P * P ≤ a * c := by
  rcases ha.lt_or_eq with ha' | ha'
  · have h1 := h (-P / a)
    have h2 := mul_nonneg ha h1
    have hq : a * (-P / a) = -P := by field_simp
    have hid : a * (a * (-P / a * (-P / a)) + 2 * P * (-P / a) + c)
        = (a * (-P / a)) * (a * (-P / a)) + 2 * P * (a * (-P / a)) + a * c := by ring
    rw [hq] at hid
    nlinarith [hid, h2]
  · subst ha'
    rcases eq_or_ne P 0 with hP | hP
    · subst hP
      simp
    · have e : 2 * P * (-(c + 1) / (2 * P)) = -(c + 1) := by field_simp
      have h2 := h (-(c + 1) / (2 * P))
      rw [e] at h2
      linarith

private lemma normSq_nonneg_of_quad (hQ : oiQuadraticStatement) (p : Parameters) (d : Dim)
    (L : Side) (hA : auxFacts p d L) (i : System) (n : ℕ) (F : Field d L)
    (hF : FieldFirst n F) : 0 ≤ normSq p i F := by
  have hz : FieldFirst n (0 : Field d L) := by
    intro x σ τ _
    rfl
  have h0 := hQ p d L hA i n 0 F hz hF 0
  linarith

private lemma cs_pairing (hQ : oiQuadraticStatement) (p : Parameters) (d : Dim) (L : Side)
    (hA : auxFacts p d L) (i : System) (n : ℕ) (F H : Field d L)
    (hF : FieldFirst n F) (hH : FieldFirst n H) :
    (mean (fun x => expect p i ∅ (fun σ => F σ x * H σ x))) ^ 2 ≤
      normSq p i F * normSq p i H := by
  have ha := normSq_nonneg_of_quad hQ p d L hA i n F hF
  have key := disc_of_quad (normSq p i F)
    (mean (fun x => expect p i ∅ (fun σ => F σ x * H σ x))) (normSq p i H) ha
    (fun t => hQ p d L hA i n F H hF hH t)
  rw [pow_two]
  exact key

private lemma mean_const_eq {d : Dim} {L : Side} (c : ℝ) :
    mean (fun _ : Torus d L => c) = c := by
  have hc : (Fintype.card (Torus d L) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  unfold mean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private lemma normSq_one {d : Dim} {L : Side} (hC : oiExpectConstStatement)
    (p : Parameters) (hA : auxFacts p d L) (i : System) :
    normSq p i (fun (_ : Config d L) (_ : Torus d L) => (1:ℝ)) = 1 := by
  have h1 : expect p i ∅ (fun _ : Config d L => (1:ℝ)) = 1 :=
    hC p d L hA i ∅ 1
  have h2 : ∀ x : Torus d L,
      expect p i ∅ (fun σ : Config d L =>
        (fun (_ : Config d L) (_ : Torus d L) => (1:ℝ)) σ x ^ 2) = 1 := by
    intro x
    simp only [one_pow]
    exact h1
  show mean (fun x : Torus d L => expect p i ∅ (fun σ : Config d L =>
    (fun (_ : Config d L) (_ : Torus d L) => (1:ℝ)) σ x ^ 2)) = 1
  rw [show (fun x : Torus d L => expect p i ∅ (fun σ : Config d L =>
    (fun (_ : Config d L) (_ : Torus d L) => (1:ℝ)) σ x ^ 2)) = fun _ => 1 from funext h2]
  exact mean_const_eq 1

private lemma normSq_abs {d : Dim} {L : Side} (p : Parameters) (i : System)
    (Z : Field d L) :
    normSq p i (fun (σ : Config d L) (x : Torus d L) => |Z σ x|) = normSq p i Z := by
  unfold normSq
  simp only [sq_abs]

public theorem OiTCauchy : Parisi.oiTCauchyStatement := by
  intro hQ hC p d L hA i n Z M hZ hM hZM
  refine ⟨?_, ?_⟩
  · intro F hF
    have hcs := cs_pairing hQ p d L hA i n F Z hF hZ
    have hF0 := normSq_nonneg_of_quad hQ p d L hA i n F hF
    have hR : rms p i F ^ 2 = normSq p i F := Real.sq_sqrt hF0
    have hRnn : 0 ≤ rms p i F := Real.sqrt_nonneg _
    have hsq : (mean (fun x => expect p i ∅ (fun σ => F σ x * Z σ x))) ^ 2
        ≤ (M * rms p i F) ^ 2 := by
      calc _ ≤ normSq p i F * normSq p i Z := hcs
        _ ≤ normSq p i F * M ^ 2 := mul_le_mul_of_nonneg_left hZM hF0
        _ = (M * rms p i F) ^ 2 := by rw [mul_pow, hR]; ring
    exact abs_le_of_sq_le_sq hsq (mul_nonneg hM hRnn)
  · have hone : FieldFirst n (fun (_ : Config d L) (_ : Torus d L) => (1:ℝ)) := by
      intro x σ τ _
      rfl
    have habs : FieldFirst n (fun (σ : Config d L) (x : Torus d L) => |Z σ x|) := by
      intro x σ τ h
      exact congrArg abs (hZ x σ τ h)
    have hcs : (mean (fun x => expect p i ∅ (fun σ => |Z σ x|))) ^ 2 ≤
        normSq p i (fun (_ : Config d L) (_ : Torus d L) => (1:ℝ)) *
          normSq p i (fun (σ : Config d L) (x : Torus d L) => |Z σ x|) := by
      have := cs_pairing hQ p d L hA i n (fun (_ : Config d L) (_ : Torus d L) => (1:ℝ))
        (fun (σ : Config d L) (x : Torus d L) => |Z σ x|) hone habs
      simpa only [one_mul] using this
    rw [normSq_one hC p hA i, normSq_abs p i Z] at hcs
    have hmain : (mean (fun x => expect p i ∅ (fun σ => |Z σ x|))) ^ 2 ≤ M ^ 2 := by
      linarith [hcs, hZM]
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hmain hM)

end Parisi.OddIteration.Proofs
