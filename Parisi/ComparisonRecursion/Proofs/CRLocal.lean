module
public import Parisi.ComparisonRecursion.Statements.Expect

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private def crAtomSum (as : List (Atom d L)) : Spatial.Test d L :=
  fun σ => (as.map (fun a => a.scalar * a.test σ)).sum

private theorem crAtomSum_nil : crAtomSum ([] : List (Atom d L)) = fun _ => 0 := by
  funext σ
  simp [crAtomSum]

private theorem crAtomSum_cons (a : Atom d L) (as : List (Atom d L)) :
    crAtomSum (a :: as) = fun σ => a.scalar * a.test σ + crAtomSum as σ := by
  funext σ
  simp [crAtomSum]

private theorem crFirst_add {n : ℕ} {F G : Spatial.Test d L}
    (hF : First n F) (hG : First n G) : First n (fun σ => F σ + G σ) := by
  intro σ τ hστ
  show F σ + G σ = F τ + G τ
  rw [hF σ τ hστ, hG σ τ hστ]

private theorem crFirst_scale {n : ℕ} (c : ℝ) {F : Spatial.Test d L}
    (hF : First n F) : First n (fun σ => c * F σ) := by
  intro σ τ hστ
  show c * F σ = c * F τ
  rw [hF σ τ hστ]

private theorem crFirst_of_atSites {n : ℕ} {Z : Finset (Torus d L)} {F : Spatial.Test d L}
    (h : AtSites n Z F) : First n F := by
  intro σ τ hστ
  exact h σ τ (fun i hi x _ => congrFun (hστ i hi) x)

private theorem crMove_zero (σ : Config d L) : move σ 0 = σ := by
  funext i z
  simp [move]

private theorem crFormValue_zero (F : Form d L) (σ : Config d L) :
    F.value σ 0 = (F.atoms.map (fun a => a.scalar * a.test σ)).sum := by
  simp [Form.value, crMove_zero]

private theorem crDiff_add (p : Parameters) (B : Finset (Torus d L))
    (hL : ∀ i, CRLaw (expect p i B)) (n : ℕ) (F G : Spatial.Test d L)
    (hF : First n F) (hG : First n G) :
    crDiff p B (fun σ => F σ + G σ) = crDiff p B F + crDiff p B G := by
  unfold crDiff
  rw [(hL System.original).add n F G hF hG, (hL System.auxiliary).add n F G hF hG]
  ring

private theorem crDiff_scale (p : Parameters) (B : Finset (Torus d L))
    (hL : ∀ i, CRLaw (expect p i B)) (n : ℕ) (c : ℝ) (F : Spatial.Test d L)
    (hF : First n F) :
    crDiff p B (fun σ => c * F σ) = c * crDiff p B F := by
  unfold crDiff
  rw [(hL System.original).scale n c F hF, (hL System.auxiliary).scale n c F hF]
  ring

private theorem crDiff_zero (p : Parameters) (B : Finset (Torus d L))
    (hL : ∀ i, CRLaw (expect p i B)) (n : ℕ) :
    crDiff p B (fun _ => (0 : ℝ)) = 0 := by
  have h := crDiff_scale p B hL n 0 (fun _ : Config d L => (0 : ℝ)) (fun σ τ _ => rfl)
  simpa using h

private theorem crAtomSum_crDiff (p : Parameters) (B : Finset (Torus d L))
    (hL : ∀ i, CRLaw (expect p i B)) (n : ℕ) :
    ∀ as : List (Atom d L), (∀ a ∈ as, First n a.test) →
      First n (crAtomSum as) ∧
      crDiff p B (crAtomSum as) = (as.map (fun a => a.scalar * crDiff p B a.test)).sum
  | [], _ => by
      rw [crAtomSum_nil]
      refine ⟨fun σ τ _ => rfl, ?_⟩
      rw [crDiff_zero p B hL n]
      simp
  | a :: as, h => by
      have ha : First n a.test := h a (by simp)
      have hs : ∀ b ∈ as, First n b.test := fun b hb => h b (by simp [hb])
      obtain ⟨hF, hE⟩ := crAtomSum_crDiff p B hL n as hs
      have hsc : First n (fun σ => a.scalar * a.test σ) := crFirst_scale a.scalar ha
      refine ⟨?_, ?_⟩
      · rw [crAtomSum_cons]
        exact crFirst_add hsc hF
      · rw [crAtomSum_cons, crDiff_add p B hL n (fun σ => a.scalar * a.test σ) (crAtomSum as)
          hsc hF, crDiff_scale p B hL n a.scalar a.test ha, hE]
        simp only [List.map_cons, List.sum_cons]

private theorem crAbsSum_bound (e : Atom d L → ℝ) (D : ℝ) :
    ∀ as : List (Atom d L), (∀ a ∈ as, |e a| ≤ D) →
      |(as.map (fun a => a.scalar * e a)).sum| ≤ (as.map (fun a => |a.scalar|)).sum * D
  | [], _ => by simp
  | a :: as, h => by
      have ha : |e a| ≤ D := h a (by simp)
      have ih := crAbsSum_bound e D as (fun b hb => h b (by simp [hb]))
      have h1 : |a.scalar * e a| ≤ |a.scalar| * D := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      have key : |a.scalar * e a| + |(as.map (fun a => a.scalar * e a)).sum|
          ≤ |a.scalar| * D + (as.map (fun a => |a.scalar|)).sum * D :=
        add_le_add h1 ih
      have htri : |a.scalar * e a + (as.map (fun a => a.scalar * e a)).sum|
          ≤ |a.scalar * e a| + |(as.map (fun a => a.scalar * e a)).sum| :=
        abs_add_le _ _
      have hfin : |a.scalar| * D + (as.map (fun a => |a.scalar|)).sum * D
          = (|a.scalar| + (as.map (fun a => |a.scalar|)).sum) * D := by ring
      simp only [List.map_cons, List.sum_cons]
      rw [← hfin]
      exact htri.trans key

public theorem CRLocal : Parisi.CRLocalStatement := by
  intro p d L B hL hD n v R F hV hW
  have hT : ∀ a ∈ F.atoms, First n a.test ∧ |crDiff p B a.test| ≤ discrepancy p B n v R := by
    intro a ha
    obtain ⟨hU, hA, hc, hr⟩ := hV a ha
    refine ⟨crFirst_of_atSites hA, ?_⟩
    have hadm : AdmissibleTest n v R a.test := by
      unfold AdmissibleTest
      exact ⟨hU, ⟨a.offsets, le_trans hc hW, hr, hA⟩⟩
    exact (hD n v R).1 a.test hadm
  have hfun : (fun σ => F.value σ 0) = crAtomSum F.atoms := by
    funext σ
    exact crFormValue_zero F σ
  rw [hfun, (crAtomSum_crDiff p B hL n F.atoms (fun a ha => (hT a ha).1)).2]
  exact crAbsSum_bound (fun a => crDiff p B a.test) (discrepancy p B n v R) F.atoms
    (fun a ha => (hT a ha).2)

end Parisi.ComparisonRecursion.Proofs
