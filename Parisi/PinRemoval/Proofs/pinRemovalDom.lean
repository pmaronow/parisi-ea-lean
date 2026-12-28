module
public import Parisi.PinRemoval.Statements.Finite

namespace Parisi.PinRemoval.Proofs

open Parisi.PinRemoval

private def pairTerm {U I : Type} [Fintype U] [Fintype I] {n : ℕ}
    (f : (Fin n → U) → ℝ) (D : U → I → ℝ) (r : U → ℝ) (i : I) : ℝ :=
  |testSum r (fun t => f t * slope r (fun u => D u i) t)| +
    |testSum r (fun t => f t * diagCoef r (fun u => D u i) t)|

private def boundFun {U I : Type} [Fintype U] [Fintype I] {n : ℕ}
    (f : (Fin n → U) → ℝ) (D : U → I → ℝ) (r : U → ℝ) : ℝ :=
  |testSum r f| + ∑ i, pairTerm f D r i

private theorem pairTerm_nonneg {U I : Type} [Fintype U] [Fintype I] {n : ℕ}
    (f : (Fin n → U) → ℝ) (D : U → I → ℝ) (r : U → ℝ) (i : I) :
    0 ≤ pairTerm f D r i :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem pairTerm_le_boundFun {U I : Type} [Fintype U] [Fintype I] {n : ℕ}
    (f : (Fin n → U) → ℝ) (D : U → I → ℝ) (r : U → ℝ) (i : I) :
    pairTerm f D r i ≤ boundFun f D r := by
  have h := Finset.single_le_sum (f := pairTerm f D r)
    (fun j _ => pairTerm_nonneg f D r j) (Finset.mem_univ i)
  unfold boundFun
  linarith [abs_nonneg (testSum r f)]

private theorem continuous_boundFun {U I : Type} [Fintype U] [Fintype I] {n : ℕ}
    (f : (Fin n → U) → ℝ) (D : U → I → ℝ) : Continuous (boundFun f D) := by
  unfold boundFun
  simp only [pairTerm, testSum, slope, diagCoef, av, joint]
  fun_prop

private theorem mem_box_of_PM {U : Type} [Fintype U] {p : U → ℝ} (hp : PM p) :
    p ∈ Set.pi Set.univ (fun _ : U => Set.Icc (0 : ℝ) 1) := by
  obtain ⟨h0, h1⟩ := hp
  refine Set.mem_pi.2 (fun u _ => ⟨h0 u, ?_⟩)
  have h := Finset.single_le_sum (f := p) (fun v _ => h0 v) (Finset.mem_univ u)
  rw [h1] at h
  exact h

private theorem exists_bound {U I : Type} [Fintype U] [Fintype I] {n : ℕ}
    (f : (Fin n → U) → ℝ) (D : U → I → ℝ) :
    ∃ B : ℝ, ∀ r : U → ℝ, PM r → boundFun f D r ≤ B := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : U => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuous_boundFun f D).continuousOn
  exact ⟨B, fun r hr => hB (Set.mem_image_of_mem _ (mem_box_of_PM hr))⟩

private theorem le_envelope {I : Type} [Fintype I] (B : ℝ) (x : I → ℝ) :
    B ≤ Parisi.Local.envelope (|B| + 1) x := by
  unfold Parisi.Local.envelope
  have hs : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hC : 0 ≤ |B| + 1 := by positivity
  have h1 : |B| + 1 ≤ (|B| + 1) * (1 + ∑ i, |x i|) := by
    nlinarith [mul_nonneg hC hs]
  have h2 := Real.add_one_le_exp ((|B| + 1) * (1 + ∑ i, |x i|))
  have h3 := le_abs_self B
  linarith

public theorem pinRemovalDom : Parisi.pinRemovalDomStatement := by
  unfold Parisi.pinRemovalDomStatement
  intro U I _ _ _ p D n f hp hd
  unfold Parisi.PinRemoval.derivData at hd
  obtain ⟨B, hB⟩ := exists_bound f D
  unfold Parisi.Local.heatDomination
  refine ⟨|B| + 1, by positivity, fun x => ⟨?_, fun i => ?_⟩⟩
  · dsimp only
    have hb := hB (p x) (hp x)
    have h0 : |testSum (p x) f| ≤ boundFun f D (p x) := by
      unfold boundFun
      have : 0 ≤ ∑ j, pairTerm f D (p x) j :=
        Finset.sum_nonneg (fun j _ => pairTerm_nonneg f D (p x) j)
      linarith
    linarith [le_envelope B x]
  · have he := hd x i
    rw [he.1, he.2]
    have hb := hB (p x) (hp x)
    have hpi := pairTerm_le_boundFun f D (p x) i
    unfold pairTerm at hpi
    linarith [le_envelope B x]

end Parisi.PinRemoval.Proofs
