module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

private theorem first_map1 {d : Dim} {L : Side} {n : ℕ} {f : Parisi.Spatial.Test d L}
    (φ : ℝ → ℝ) (hf : Parisi.Spatial.First n f) :
    Parisi.Spatial.First n (fun σ => φ (f σ)) := by
  intro σ τ h
  show φ (f σ) = φ (f τ)
  rw [hf σ τ h]

private theorem first_map2 {d : Dim} {L : Side} {n : ℕ} {f g : Parisi.Spatial.Test d L}
    (φ : ℝ → ℝ → ℝ) (hf : Parisi.Spatial.First n f) (hg : Parisi.Spatial.First n g) :
    Parisi.Spatial.First n (fun σ => φ (f σ) (g σ)) := by
  intro σ τ h
  show φ (f σ) (g σ) = φ (f τ) (g τ)
  rw [hf σ τ h, hg σ τ h]

private theorem mean_lin {V : Type} [Fintype V] (a : ℝ) (f g : V → ℝ) :
    Parisi.mean (fun x => a * f x + g x) = a * Parisi.mean f + Parisi.mean g := by
  unfold Parisi.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem mean_nonneg_of {V : Type} [Fintype V] {f : V → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ Parisi.mean f := by
  unfold Parisi.mean
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

private theorem expect_nonneg_of_pos {d : Dim} {L : Side}
    (hDom : Parisi.oiExpectDomStatement) (p : Parisi.Parameters)
    (haux : Parisi.Spatial.auxFacts p d L) (i : Parisi.Spatial.System) (n : ℕ)
    (f : Parisi.Spatial.Test d L) (hf : Parisi.Spatial.First n f) (hpos : ∀ σ, 0 ≤ f σ) :
    0 ≤ Parisi.Spatial.expect p i ∅ f := by
  have h := hDom p d L haux i ∅ n f f hf hf (fun σ => le_of_eq (abs_of_nonneg (hpos σ)))
  exact le_trans (abs_nonneg _) h

public theorem OiTQuadratic : Parisi.oiTQuadraticStatement := by
  intro hLin hDom p d L haux i n F Z hF hZ t

  have key : ∀ x, Parisi.Spatial.expect p i ∅ (fun σ => (t * F σ x + Z σ x) ^ 2) =
      (t * t) * Parisi.Spatial.expect p i ∅ (fun σ => F σ x ^ 2) +
        ((2 * t) * Parisi.Spatial.expect p i ∅ (fun σ => F σ x * Z σ x) +
          Parisi.Spatial.expect p i ∅ (fun σ => Z σ x ^ 2)) := by
    intro x
    have hx : Parisi.Spatial.First n (fun σ => F σ x) := hF x
    have hz : Parisi.Spatial.First n (fun σ => Z σ x) := hZ x
    have hf1 : Parisi.Spatial.First n (fun σ => F σ x ^ 2) := first_map1 (fun y => y ^ 2) hx
    have hf2 : Parisi.Spatial.First n (fun σ => F σ x * Z σ x) :=
      first_map2 (fun a b => a * b) hx hz
    have hg2 : Parisi.Spatial.First n (fun σ => Z σ x ^ 2) := first_map1 (fun y => y ^ 2) hz
    have hg1 : Parisi.Spatial.First n (fun σ => (2 * t) * (F σ x * Z σ x) + Z σ x ^ 2) :=
      first_map2 (fun a b => (2 * t) * a + b) hf2 hg2
    have l1 : Parisi.Spatial.expect p i ∅
        (fun σ => (t * t) * (F σ x ^ 2) + ((2 * t) * (F σ x * Z σ x) + Z σ x ^ 2)) =
        (t * t) * Parisi.Spatial.expect p i ∅ (fun σ => F σ x ^ 2) +
          Parisi.Spatial.expect p i ∅ (fun σ => (2 * t) * (F σ x * Z σ x) + Z σ x ^ 2) :=
      hLin p d L haux i ∅ n (fun σ => F σ x ^ 2)
        (fun σ => (2 * t) * (F σ x * Z σ x) + Z σ x ^ 2) (t * t) hf1 hg1
    have l2 : Parisi.Spatial.expect p i ∅
        (fun σ => (2 * t) * (F σ x * Z σ x) + Z σ x ^ 2) =
        (2 * t) * Parisi.Spatial.expect p i ∅ (fun σ => F σ x * Z σ x) +
          Parisi.Spatial.expect p i ∅ (fun σ => Z σ x ^ 2) :=
      hLin p d L haux i ∅ n (fun σ => F σ x * Z σ x) (fun σ => Z σ x ^ 2) (2 * t) hf2 hg2
    have e : ∀ σ, (t * F σ x + Z σ x) ^ 2 =
        (t * t) * (F σ x ^ 2) + ((2 * t) * (F σ x * Z σ x) + Z σ x ^ 2) :=
      fun σ => by ring
    have e2 : Parisi.Spatial.expect p i ∅ (fun σ => (t * F σ x + Z σ x) ^ 2) =
        Parisi.Spatial.expect p i ∅
          (fun σ => (t * t) * (F σ x ^ 2) + ((2 * t) * (F σ x * Z σ x) + Z σ x ^ 2)) :=
      congrArg (Parisi.Spatial.expect p i ∅) (funext e)
    rw [e2, l1, l2]

  have hnn : ∀ x, 0 ≤ Parisi.Spatial.expect p i ∅ (fun σ => (t * F σ x + Z σ x) ^ 2) := by
    intro x
    exact expect_nonneg_of_pos hDom p haux i n (fun σ => (t * F σ x + Z σ x) ^ 2)
      (first_map2 (fun a b => (t * a + b) ^ 2) (hF x) (hZ x)) (fun σ => sq_nonneg _)
  have hmean : 0 ≤ Parisi.mean
      (fun x => Parisi.Spatial.expect p i ∅ (fun σ => (t * F σ x + Z σ x) ^ 2)) :=
    mean_nonneg_of hnn
  have hcong : Parisi.mean
      (fun x => Parisi.Spatial.expect p i ∅ (fun σ => (t * F σ x + Z σ x) ^ 2)) =
      Parisi.mean (fun x => (t * t) * Parisi.Spatial.expect p i ∅ (fun σ => F σ x ^ 2) +
        ((2 * t) * Parisi.Spatial.expect p i ∅ (fun σ => F σ x * Z σ x) +
          Parisi.Spatial.expect p i ∅ (fun σ => Z σ x ^ 2))) :=
    congrArg Parisi.mean (funext key)
  have hA : Parisi.mean (fun x => (t * t) * Parisi.Spatial.expect p i ∅ (fun σ => F σ x ^ 2) +
        ((2 * t) * Parisi.Spatial.expect p i ∅ (fun σ => F σ x * Z σ x) +
          Parisi.Spatial.expect p i ∅ (fun σ => Z σ x ^ 2))) =
      (t * t) * Parisi.mean (fun x => Parisi.Spatial.expect p i ∅ (fun σ => F σ x ^ 2)) +
        ((2 * t) * Parisi.mean (fun x => Parisi.Spatial.expect p i ∅ (fun σ => F σ x * Z σ x)) +
          Parisi.mean (fun x => Parisi.Spatial.expect p i ∅ (fun σ => Z σ x ^ 2))) := by
    rw [mean_lin, mean_lin]
  have hfinal : 0 ≤ Parisi.mean (fun x => Parisi.Spatial.expect p i ∅ (fun σ => F σ x ^ 2)) * (t * t) +
      2 * Parisi.mean (fun x => Parisi.Spatial.expect p i ∅ (fun σ => F σ x * Z σ x)) * t +
        Parisi.mean (fun x => Parisi.Spatial.expect p i ∅ (fun σ => Z σ x ^ 2)) := by
    have h := hmean
    rw [hcong, hA] at h
    linarith [h]
  unfold Parisi.Spatial.normSq
  exact hfinal

end Parisi.OddIteration.Proofs
