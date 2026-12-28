module
public import Parisi.OddIteration.Statements.Tree

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private theorem oi_scale (P : OiCert) (hS : oiStable P) (s a : ℝ) (z : OiPair)
    (ha : 0 ≤ a) (hP : P a z) : P (|s| * a) (fun i => s * z i) := by
  obtain ⟨h0, -, h3⟩ := hS
  have h := h3 a 0 s z (fun _ => 0) ha le_rfl hP h0
  simpa using h

private theorem oi_add (P : OiCert) (hS : oiStable P) (x y : ℝ) (F G : OiPair)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hF : P x F) (hG : P y G) :
    P (x + y) (fun i => F i + G i) := by
  obtain ⟨-, -, h3⟩ := hS
  have h := h3 x y 1 F G hx hy hF hG
  simpa using h

private theorem oi_mass_nonneg {d : Dim} {L : Side} (l : List (ℝ × Node d L)) :
    0 ≤ Parisi.Spatial.mass l := by
  unfold Parisi.Spatial.mass
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _)

private theorem oi_charged_nonneg {d : Dim} {L : Side} (j : ℕ) (l : List (ℝ × Node d L)) :
    0 ≤ oiCharged j l := by
  unfold oiCharged
  exact add_nonneg (oi_mass_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (oi_mass_nonneg _))

private theorem oi_mass_append {d : Dim} {L : Side} (x y : List (ℝ × Node d L)) :
    Parisi.Spatial.mass (x ++ y) = Parisi.Spatial.mass x + Parisi.Spatial.mass y := by
  unfold Parisi.Spatial.mass
  rw [List.map_append, List.sum_append]

private theorem oi_charged_append {d : Dim} {L : Side} (j : ℕ) (x y : List (ℝ × Node d L)) :
    oiCharged j (x ++ y) = oiCharged j x + oiCharged j y := by
  unfold oiCharged
  simp only [List.filter_append, oi_mass_append]
  ring

private theorem oi_sum_cons {d : Dim} {L : Side} (Z : Node d L → OiPair) (h : ℕ)
    (a : ℝ × Node d L) (l : List (ℝ × Node d L)) :
    oiSum Z h (a :: l) = fun i => oiSum Z h [a] i + oiSum Z h l i := by
  funext i
  simp only [oiSum, Parisi.Spatial.evalList, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

private theorem oi_sum_nil {d : Dim} {L : Side} (Z : Node d L → OiPair) (h : ℕ) :
    oiSum Z h [] = fun _ => 0 := by
  funext i
  simp [oiSum, Parisi.Spatial.evalList]

private theorem oi_elem {d : Dim} {L : Side} (P : OiCert) (hS : oiStable P)
    (Z : Node d L → OiPair) (h j : ℕ) (u : ℝ) (hu : 0 ≤ u) (a : ℝ × Node d L)
    (ha : (len a.2.chain = j+1 ∨ len a.2.chain < j) ∧
      P u (oiValue Z (oiInc h j (len a.2.chain)) a.2)) :
    P (oiCharged j [a] * u) (oiSum Z h [a]) := by
  obtain ⟨hcase, hP⟩ := ha
  have hd : (d.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  rcases hcase with hg | hs
  ·
    have hns : ¬ len a.2.chain < j := by omega
    have hinc : oiInc h j (len a.2.chain) = h := by
      unfold oiInc
      simp [hns]
    rw [hinc] at hP
    have hc : oiCharged j [a] = |a.1| := by
      unfold oiCharged
      simp [Parisi.Spatial.mass, hg]
    have hF : oiSum Z h [a] = fun i => a.1 * oiValue Z h a.2 i := by
      funext i
      simp only [oiSum, oiValue, oiDiscount, Parisi.Spatial.evalList, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      ring
    rw [hc, hF]
    exact oi_scale P hS a.1 u (oiValue Z h a.2) hu hP
  ·

    have hinc : oiInc h j (len a.2.chain) = h + 1 := by
      unfold oiInc
      simp [hs]
    rw [hinc] at hP
    have hne : ¬ len a.2.chain = j+1 := by omega
    have hc : oiCharged j [a] = (d.val:ℝ) * |a.1| := by
      unfold oiCharged
      simp [Parisi.Spatial.mass, hne, hs]
    have hdd : (d.val:ℝ) * (1 / (d.val:ℝ)) = 1 := mul_one_div_cancel hd
    have hscaled := oi_scale P hS (a.1 * (d.val:ℝ)) u (oiValue Z (h+1) a.2) hu hP
    have hF : oiSum Z h [a] = fun i => a.1 * (d.val:ℝ) * oiValue Z (h+1) a.2 i := by
      funext i
      simp only [oiSum, oiValue, oiDiscount, Parisi.Spatial.evalList, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      linear_combination (-(a.1 * (1 / (d.val:ℝ)) ^ h * Z a.2 i)) * hdd
    have hcost : oiCharged j [a] * u = |a.1 * (d.val:ℝ)| * u := by
      rw [hc, abs_mul, Nat.abs_cast]
      ring
    rw [hcost, hF]
    exact hscaled

private theorem oi_fold_list {d : Dim} {L : Side} (P : OiCert) (hS : oiStable P)
    (Z : Node d L → OiPair) (h j : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∀ l : List (ℝ × Node d L),
      (∀ a ∈ l, (len a.2.chain = j+1 ∨ len a.2.chain < j) ∧
        P u (oiValue Z (oiInc h j (len a.2.chain)) a.2)) →
      P (oiCharged j l * u) (oiSum Z h l)
  | [], _ => by
    have hc : oiCharged j ([] : List (ℝ × Node d L)) = 0 := by
      simp [oiCharged, Parisi.Spatial.mass]
    rw [hc, zero_mul, oi_sum_nil]
    obtain ⟨h0, -, -⟩ := hS
    exact h0
  | a :: rest, hl => by
    have ha := hl a (List.mem_cons_self)
    have hr := oi_fold_list P hS Z h j u hu rest
      (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have hcons : oiCharged j (a :: rest) = oiCharged j [a] + oiCharged j rest :=
      oi_charged_append j [a] rest
    have he := oi_elem P hS Z h j u hu a ha
    have key := oi_add P hS (oiCharged j [a] * u) (oiCharged j rest * u)
      (oiSum Z h [a]) (oiSum Z h rest)
      (mul_nonneg (oi_charged_nonneg j [a]) hu)
      (mul_nonneg (oi_charged_nonneg j rest) hu) he hr
    rw [hcons, oi_sum_cons Z h a rest, add_mul]
    exact key

public theorem OiFold : Parisi.oiFoldStatement := by
  unfold Parisi.oiFoldStatement
  intro d L P Z h j l u hS hu hl
  exact ⟨oi_charged_nonneg j l, oi_fold_list P hS Z h j u hu l hl⟩

end Parisi.OddIteration.Proofs
