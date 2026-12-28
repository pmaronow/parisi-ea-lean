module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

open Finset
open scoped Classical

section Private

variable {d : Dim} {V : Type} [AddCommGroup V]

private noncomputable def signedSet (e : Axis d → V) : Finset V :=
  Finset.univ.image (gsSigned e)

private lemma mem_signedSet_iff (e : Axis d → V) (z : V) :
    z ∈ Set.range (gsSigned e) ↔ z ∈ signedSet e := by
  simp [signedSet]

private lemma gsK_eq_zero_of_not_mem (e : Axis d → V) {z : V} (h : z ∉ signedSet e) :
    gsK e z = 0 := by
  have h' : z ∉ Set.range (gsSigned e) := fun hz => h ((mem_signedSet_iff e z).1 hz)
  simp only [gsK, h', ↓reduceIte]

private lemma gsK_eq_of_mem (e : Axis d → V) {z : V} (h : z ∈ signedSet e) :
    gsK e z = (2 * (d.val : ℝ))⁻¹ := by
  have h' : z ∈ Set.range (gsSigned e) := (mem_signedSet_iff e z).2 h
  simp only [gsK, h', ↓reduceIte]

private lemma neg_mem_range (e : Axis d → V) {z : V} (h : z ∈ Set.range (gsSigned e)) :
    -z ∈ Set.range (gsSigned e) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := h
  refine ⟨(a, !b), ?_⟩
  cases b <;> simp [gsSigned]

private lemma gsK_neg (e : Axis d → V) (z : V) : gsK e (-z) = gsK e z := by
  by_cases h : z ∈ Set.range (gsSigned e)
  · have h' : -z ∈ Set.range (gsSigned e) := neg_mem_range e h
    simp only [gsK, h, h', ↓reduceIte]
  · have h' : -z ∉ Set.range (gsSigned e) := fun hz => h (by simpa using neg_mem_range e hz)
    simp only [gsK, h, h', ↓reduceIte]

private lemma gsK_zero (e : Axis d → V) (he : ∀ i, e i ≠ 0) : gsK e 0 = 0 := by
  have h0 : (0 : V) ∉ Set.range (gsSigned e) := by
    rintro ⟨⟨a, b⟩, h⟩
    cases b <;> simp [gsSigned, he a] at h
  simp only [gsK, h0, ↓reduceIte]

private lemma card_signedSet (e : Axis d → V) (hinj : Function.Injective (gsSigned e)) :
    (signedSet e).card = d.val * 2 := by
  unfold signedSet
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]

private lemma sum_gsK (e : Axis d → V) (hinj : Function.Injective (gsSigned e)) :
    ∑ z ∈ signedSet e, gsK e z = 1 := by
  have hd : (d.val : ℝ) ≠ 0 := by
    exact_mod_cast d.pos.ne'
  have h2 : (2 * (d.val : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hd
  rw [Finset.sum_congr rfl (fun z hz => gsK_eq_of_mem e hz), Finset.sum_const,
    card_signedSet e hinj, nsmul_eq_mul]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp

end Private

public theorem GSKernel : Parisi.GSKernelStatement := by
  unfold Parisi.GSKernelStatement
  intro d V _ e he
  obtain ⟨hinj, hne, -⟩ := he
  have hS : Summable (gsK e) :=
    summable_of_ne_finset_zero (s := signedSet e) (fun z hz => gsK_eq_zero_of_not_mem e hz)
  have hT : ∑' z, gsK e z = 1 := by
    rw [tsum_eq_sum (s := signedSet e) (fun z hz => gsK_eq_zero_of_not_mem e hz)]
    exact sum_gsK e hinj
  have hR : Summable (fun z => Real.sqrt (gsK e z)) :=
    summable_of_ne_finset_zero (s := signedSet e) (fun z hz => by
      rw [gsK_eq_zero_of_not_mem e hz, Real.sqrt_zero])
  refine ⟨?_, hR⟩
  unfold SpinGlass.IsKernel
  exact ⟨fun z => by unfold gsK; split_ifs <;> positivity, gsK_zero e hne,
    fun z => gsK_neg e z, hS, hT⟩

end Parisi.GibbsSpecification.Proofs
