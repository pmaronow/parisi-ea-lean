module
public import Parisi.TaylorExpansion.Statements.Evaluation

namespace Parisi.TaylorExpansion.Proofs

open Parisi

variable {d : Dim} {L : Side}

private theorem first_mono {n q : ℕ} {f : Spatial.Test d L}
    (hf : Spatial.First n f) (hnq : n ≤ q) : Spatial.First q f := by
  intro σ τ h
  exact hf σ τ fun i hi => h i (lt_of_lt_of_le hi hnq)

private theorem first_mul {n : ℕ} {f g : Spatial.Test d L}
    (hf : Spatial.First n f) (hg : Spatial.First n g) :
    Spatial.First n (fun σ => f σ * g σ) := by
  intro σ τ h
  show f σ * g σ = f τ * g τ
  rw [hf σ τ h, hg σ τ h]

private theorem first_neg {n : ℕ} {f : Spatial.Test d L}
    (hf : Spatial.First n f) : Spatial.First n (fun σ => -f σ) := by
  intro σ τ h
  show -f σ = -f τ
  rw [hf σ τ h]

private theorem first_sum {ι : Type} [Fintype ι] {n : ℕ} {T : ι → Spatial.Test d L}
    (hT : ∀ y, Spatial.First n (T y)) :
    Spatial.First n (fun σ => ∑ y, T y σ) := by
  intro σ τ h
  show ∑ y, T y σ = ∑ y, T y τ
  exact Finset.sum_congr rfl fun y _ => hT y σ τ h

private theorem expect_neg_sum {ι : Type} [Fintype ι] (p : Parameters) (i : Spatial.System)
    (B : Finset (Torus d L)) (q : ℕ) (T : ι → Spatial.Test d L)
    (hLin : tayLinear p d L) (hT : ∀ y, Spatial.First q (T y)) :
    Spatial.expect p i B (fun σ => -(∑ y, T y σ)) =
      -(∑ y, Spatial.expect p i B (T y)) := by
  unfold tayLinear at hLin
  obtain ⟨E, hE, -⟩ := hLin i B q
  have hfirst : Spatial.First q (fun σ => -(∑ y, T y σ)) := first_neg (first_sum hT)
  have hfun : (fun σ => -(∑ y, T y σ)) = -(∑ y, T y) := by
    funext σ
    simp [Finset.sum_apply]
  rw [← hE _ hfirst, hfun, map_neg, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => hE (T y) (hT y)

private theorem first_term (N : Spatial.Node d L) (F : Spatial.Field d L) (P : Spatial.Form d L)
    (r : Torus d L) (n v R q S : ℕ) (x y : Torus d L)
    (hC : tayChainFirst d L) (hF : tayFormFirst d L)
    (hN : N.OK r n v R) (hFn : Spatial.FieldFirst n F) (hnq : n ≤ q) (hP : P.Valid q S) :
    Spatial.First q (fun σ => Spatial.interaction N F x y σ * P.value σ y) := by
  unfold Spatial.Node.OK at hN
  obtain ⟨hCh, hSm, -, -⟩ := hN
  unfold Spatial.Form.Small at hSm
  obtain ⟨hInV, -⟩ := hSm
  have hIn : ∀ z, Spatial.First n (fun σ => N.input.value σ z) := hF N.input n R hInV
  have hPv : ∀ z, Spatial.First q (fun σ => P.value σ z) := hF P q S hP
  have hA : Spatial.First n (fun σ => F σ x) := hFn x
  have hM : Spatial.First n (fun σ => Spatial.matrix N.chain σ false x y) :=
    hC N.chain r n R hCh x y
  have h3 : Spatial.First n
      (fun σ => F σ x * Spatial.matrix N.chain σ false x y * N.input.value σ y) :=
    first_mul (first_mul hA hM) (hIn y)
  exact first_mul (first_mono h3 hnq) (hPv y)

private theorem sum_identity (N : Spatial.Node d L) (F : Spatial.Field d L) (P : Spatial.Form d L)
    (x : Torus d L) (σ : Spatial.Config d L) :
    F σ x * taySumAt N P σ x =
      -(∑ y, Spatial.interaction N F x y σ * P.value σ y) := by
  simp only [taySumAt, Spatial.interaction]
  rw [mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

private theorem site_gather (p : Parameters) (i : Spatial.System) (B : Finset (Torus d L))
    (N : Spatial.Node d L) (F : Spatial.Field d L) (P : Spatial.Form d L) (x : Torus d L) (q : ℕ)
    (hLin : tayLinear p d L)
    (hT : ∀ y, Spatial.First q (fun σ => Spatial.interaction N F x y σ * P.value σ y)) :
    Spatial.expect p i (Spatial.shiftPins x B) (fun σ => F σ x * taySumAt N P σ x) =
      -(∑ y, Spatial.expect p i (Spatial.shiftPins x B)
        (fun σ => Spatial.interaction N F x y σ * P.value σ y)) := by
  have hfun : (fun σ => F σ x * taySumAt N P σ x) =
      fun σ => -(∑ y, Spatial.interaction N F x y σ * P.value σ y) :=
    funext fun σ => sum_identity N F P x σ
  rw [hfun]
  exact expect_neg_sum p i _ q
    (fun y σ => Spatial.interaction N F x y σ * P.value σ y) hLin hT

public theorem TayGather : Parisi.TayGatherStatement := by
  unfold TayGatherStatement
  intro p d L hS hLin
  unfold taySlots at hS
  obtain ⟨hF, hC, -⟩ := hS
  unfold tayGather
  intro i B N r n v R q S F P hN hFn hnq hP
  unfold Spatial.FieldFirst at hFn
  have hT : ∀ x y, Spatial.First q
      (fun σ => Spatial.interaction N F x y σ * P.value σ y) :=
    fun x y => first_term N F P r n v R q S x y hC hF hN
      (fun z => hFn z) hnq hP
  have hsite : ∀ x, Spatial.expect p i (Spatial.shiftPins x B)
      (fun σ => F σ x * taySumAt N P σ x) =
      -(∑ y, Spatial.expect p i (Spatial.shiftPins x B)
        (fun σ => Spatial.interaction N F x y σ * P.value σ y)) :=
    fun x => site_gather p i B N F P x q hLin (hT x)
  unfold tayMain tayAverage
  simp only [hsite, Parisi.mean, Finset.sum_neg_distrib, neg_div]

end Parisi.TaylorExpansion.Proofs
