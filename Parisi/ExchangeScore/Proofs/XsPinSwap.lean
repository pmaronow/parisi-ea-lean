module
public import Parisi.ExchangeScore.Statements.Endpoint

namespace Parisi.ExchangeScore.Proofs

open Parisi

private lemma ne_of_mem_of_not_mem {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {x z : Torus d L} (hx : x ∉ B) (hz : z ∈ B) : z ≠ x := by
  rintro rfl
  exact hx hz

private lemma swap_fix_of_not_mem {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {x y : Torus d L} (hx : x ∉ B) (hy : y ∉ B) {z : Torus d L} (hz : z ∈ B) :
    Equiv.swap x y z = z :=
  Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hz) (ne_of_mem_of_not_mem hy hz)

private lemma pinEvent_comp_swap_iff {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {x y : Torus d L} (hx : x ∉ B) (hy : y ∉ B) (c : Spin (Torus d L)) :
    c ∈ pinEvent B ↔ (c ∘ Equiv.swap x y) ∈ pinEvent B := by
  change (∀ z ∈ B, c z = true) ↔ ∀ z ∈ B, c (Equiv.swap x y z) = true
  constructor
  · intro h z hz
    rw [swap_fix_of_not_mem hx hy hz]
    exact h z hz
  · intro h z hz
    have hz' := h z hz
    rwa [swap_fix_of_not_mem hx hy hz] at hz'

private lemma xsWeight_conj {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {x y : Torus d L} (hx : x ∉ B) (hy : y ∉ B) (H' H : XsH d L)
    (hc : ∀ c, H' c = H (c ∘ Equiv.swap x y)) (c : XsSpin d L) :
    xsWeight B H' c = xsWeight B H (c ∘ Equiv.swap x y) := by
  unfold xsWeight
  rw [hc c]
  by_cases h : c ∈ pinEvent B
  · have h' : c ∘ Equiv.swap x y ∈ pinEvent B := (pinEvent_comp_swap_iff hx hy c).mp h
    simp only [h, h', ↓reduceIte]
  · have h' : c ∘ Equiv.swap x y ∉ pinEvent B :=
      fun h'' => h ((pinEvent_comp_swap_iff hx hy c).mpr h'')
    simp only [h, h', ↓reduceIte]

private lemma xsZ_conj {d : Dim} {L : Side} {B : Finset (Torus d L)}
    {x y : Torus d L} (hx : x ∉ B) (hy : y ∉ B) (H' H : XsH d L)
    (hc : ∀ c, H' c = H (c ∘ Equiv.swap x y)) :
    xsZ B H' = xsZ B H := by
  unfold xsZ
  rw [Finset.sum_congr rfl (fun c _ => xsWeight_conj hx hy H' H hc c)]
  exact Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap x y).symm (Equiv.refl Bool))
    (fun c => xsWeight B H c)

public theorem XsPinSwap : Parisi.XsPinSwapStatement := by
  unfold Parisi.XsPinSwapStatement
  intro d L B x y hx hy H' H hc c
  have hc' : ∀ c, H' c = H (c ∘ Equiv.swap x y) := hc
  unfold xsQ
  rw [xsZ_conj hx hy H' H hc', xsWeight_conj hx hy H' H hc' c]

end Parisi.ExchangeScore.Proofs
