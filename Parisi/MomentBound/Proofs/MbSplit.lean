module
public import Parisi.MomentBound.Statements.Self

namespace Parisi.MomentBound.Proofs

open Parisi Parisi.Spatial

private lemma first_comp2 {d : Dim} {L : Side} {n : ℕ} {F G : Test d L}
    (f : ℝ → ℝ → ℝ) (hF : First n F) (hG : First n G) :
    First n (fun σ => f (F σ) (G σ)) := by
  intro σ τ h
  show f (F σ) (G σ) = f (F τ) (G τ)
  rw [hF σ τ h, hG σ τ h]

private lemma pow_split_identity {a lo g : ℝ} {m : ℕ} (hm : 1 ≤ m) (h : a = 2 * lo + g)
    (w : ℝ) :
    w * |a| ^ (2 * m) = 2 * (w * (a ^ (2 * m - 1) * lo)) + w * (a ^ (2 * m - 1) * g) := by
  have e1 : |a| ^ (2 * m) = a ^ (2 * m) := pow_abs_two_mul a
  have e2 : a ^ (2 * m) = a ^ (2 * m - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 * m by omega)]
  have e3 : a ^ (2 * m - 1) * a = a ^ (2 * m - 1) * (2 * lo + g) := by
    rw [← h]
  rw [e1, e2, e3]
  ring

private lemma mean_const_real {V : Type} [Fintype V] [Nonempty V] (c : ℝ) :
    Parisi.mean (fun _ : V => c) = c := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold Parisi.mean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private lemma mean_two_mul_add {V : Type} [Fintype V] (a b : V → ℝ) :
    Parisi.mean (fun x => 2 * a x + b x) = 2 * Parisi.mean a + Parisi.mean b := by
  unfold Parisi.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

public theorem MbSplit : Parisi.MbSplitStatement := by
  unfold Parisi.MbSplitStatement
  intro p d L i m hlaw hm hat hX hG hsplit
  obtain ⟨w, -, -, -, hexp⟩ := hlaw
  have hm1 : 1 ≤ m := by omega
  have hX' : ∀ x, First 2 (fun σ => mbX d L σ x) := hX
  have hG' : ∀ x, First 2 (fun σ => gradHi d L σ x) := hG
  have hat' : ∀ x, expect p i (∅ : Finset (Torus d L)) (fun σ => |mbX d L σ x| ^ (2 * m))
      = mbM p d L i m := hat

  have hLo : ∀ x, First 2 (fun σ => mbLow d L σ x) := by
    intro x σ τ h
    have h1 : mbX d L σ x = mbX d L τ x := hX' x σ τ h
    have h2 : gradHi d L σ x = gradHi d L τ x := hG' x σ τ h
    have e1 := hsplit σ x
    have e2 := hsplit τ x
    show mbLow d L σ x = mbLow d L τ x
    linarith

  have hkey : ∀ x, mbM p d L i m =
      2 * expect p i (∅ : Finset (Torus d L)) (fun σ => mbPower d L m σ x * mbLow d L σ x)
      + expect p i (∅ : Finset (Torus d L)) (fun σ => mbPower d L m σ x * gradHi d L σ x) := by
    intro x
    have hF1 : First 2 (fun σ => mbPower d L m σ x * mbLow d L σ x) :=
      first_comp2 (fun a b : ℝ => a ^ (2 * m - 1) * b) (hX' x) (hLo x)
    have hF2 : First 2 (fun σ => mbPower d L m σ x * gradHi d L σ x) :=
      first_comp2 (fun a b : ℝ => a ^ (2 * m - 1) * b) (hX' x) (hG' x)
    have hF3 : First 2 (fun σ => |mbX d L σ x| ^ (2 * m)) :=
      first_comp2 (fun a _ : ℝ => |a| ^ (2 * m)) (hX' x) (hX' x)
    have hE1 : expect p i (∅ : Finset (Torus d L)) (fun σ => mbPower d L m σ x * mbLow d L σ x)
        = ∑ q, w q * (mbPower d L m (mbFill q) x * mbLow d L (mbFill q) x) :=
      hexp _ hF1
    have hE2 : expect p i (∅ : Finset (Torus d L)) (fun σ => mbPower d L m σ x * gradHi d L σ x)
        = ∑ q, w q * (mbPower d L m (mbFill q) x * gradHi d L (mbFill q) x) :=
      hexp _ hF2
    have hE3 : expect p i (∅ : Finset (Torus d L)) (fun σ => |mbX d L σ x| ^ (2 * m))
        = ∑ q, w q * |mbX d L (mbFill q) x| ^ (2 * m) :=
      hexp _ hF3
    calc mbM p d L i m
        = expect p i (∅ : Finset (Torus d L)) (fun σ => |mbX d L σ x| ^ (2 * m)) :=
          (hat' x).symm
      _ = ∑ q, w q * |mbX d L (mbFill q) x| ^ (2 * m) := hE3
      _ = ∑ q, (2 * (w q * (mbPower d L m (mbFill q) x * mbLow d L (mbFill q) x))
            + w q * (mbPower d L m (mbFill q) x * gradHi d L (mbFill q) x)) :=
          Finset.sum_congr rfl (fun q _ => pow_split_identity hm1 (hsplit (mbFill q) x) (w q))
      _ = 2 * ∑ q, w q * (mbPower d L m (mbFill q) x * mbLow d L (mbFill q) x)
            + ∑ q, w q * (mbPower d L m (mbFill q) x * gradHi d L (mbFill q) x) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * expect p i (∅ : Finset (Torus d L)) (fun σ => mbPower d L m σ x * mbLow d L σ x)
            + expect p i (∅ : Finset (Torus d L)) (fun σ => mbPower d L m σ x * gradHi d L σ x) := by
          rw [hE1, hE2]

  have hmean : Parisi.mean (fun _ : Torus d L => mbM p d L i m)
      = Parisi.mean (fun x => 2 * expect p i (∅ : Finset (Torus d L))
          (fun σ => mbPower d L m σ x * mbLow d L σ x)
          + expect p i (∅ : Finset (Torus d L)) (fun σ => mbPower d L m σ x * gradHi d L σ x)) := by
    unfold Parisi.mean
    congr 1
    exact Finset.sum_congr rfl (fun x _ => hkey x)
  calc mbM p d L i m
      = Parisi.mean (fun _ : Torus d L => mbM p d L i m) := (mean_const_real _).symm
    _ = Parisi.mean (fun x => 2 * expect p i (∅ : Finset (Torus d L))
          (fun σ => mbPower d L m σ x * mbLow d L σ x)
          + expect p i (∅ : Finset (Torus d L)) (fun σ => mbPower d L m σ x * gradHi d L σ x)) :=
        hmean
    _ = 2 * Parisi.mean (fun x => expect p i (∅ : Finset (Torus d L))
          (fun σ => mbPower d L m σ x * mbLow d L σ x))
        + Parisi.mean (fun x => expect p i (∅ : Finset (Torus d L))
          (fun σ => mbPower d L m σ x * gradHi d L σ x)) :=
        mean_two_mul_add _ _
    _ = 2 * (mbNode d L).eval p i (mbPower d L m) + mbPairing p i (mbPower d L m) (gradHi d L) :=
        rfl

end Parisi.MomentBound.Proofs
