module
public import Parisi.ComparisonRecursion.Statements.Orders

namespace Parisi.ComparisonRecursion.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem form_first (k R : ℕ) (F : Form d L) (hF : F.Valid k R) (x : Torus d L) :
    First k (fun σ => F.value σ x) := by
  intro σ τ hστ
  show (F.atoms.map (fun a => a.scalar * a.test (move σ x))).sum
      = (F.atoms.map (fun a => a.scalar * a.test (move τ x))).sum
  congr 1
  apply List.map_congr_left
  intro a ha
  obtain ⟨_, hat, _, _⟩ := hF a ha
  congr 1
  apply hat
  intro i hi y _
  show σ i (x + y) = τ i (x + y)
  exact congrFun (hστ i hi) (x + y)

private theorem first_of_u {k a a' : ℕ} (ha : a < k) (ha' : a' < k)
    (g : (Torus d L → ℝ) → ℝ) :
    First k (fun σ => g (u σ a a')) := by
  intro σ τ hστ
  have h1 : σ a = τ a := hστ a ha
  have h2 : σ a' = τ a' := hστ a' ha'
  have hu : u σ a a' = u τ a a' := by
    funext x
    simp only [u, h1, h2]
  show g (u σ a a') = g (u τ a a')
  rw [hu]

private theorem first_mul {k : ℕ} (f g : Config d L → ℝ) (hf : First k f) (hg : First k g) :
    First k (fun σ => f σ * g σ) := by
  intro σ τ h
  show f σ * g σ = f τ * g τ
  rw [hf σ τ h, hg σ τ h]

private theorem applyChain_nil_apply (ψ : Field d L) (σ : Config d L) (x : Torus d L) :
    applyChain ([] : Chain d L) ψ σ x = ψ σ x := by
  simp [applyChain, act, matrix, identity]

public theorem CRSplit : Parisi.CRSplitStatement := by
  intro hconv htrans _hfirst p d L c A K hD B b s a a' k R F ψ hak ha'k hFsmall _hψsmall hψv i
  obtain ⟨hrow, -⟩ := hD.chain
  have hLaw : CRLaw (expect p i B) := hD.base.laws (torusK d L) i B

  have hdec : ∀ σ, row s a a' σ b
      = highField s a a' σ b + act (convolve s) (phiDiff s a a' σ) b := by
    intro σ
    exact congrFun (hrow s a a' σ) b

  have hconvσ : ∀ σ, act (convolve s) (phiDiff s a a' σ) b
      = 2 * applyChain [Factor.conv s] ψ.value σ 0 :=
    fun σ => hconv htrans hD.geo d L s b a a' ψ hψv σ

  have hF0 : First k (fun σ => F.value σ 0) := form_first k R F hFsmall.1 0
  have hHF : First k (fun σ => highField s a a' σ b) :=
    first_of_u hak ha'k (fun v => act (high d L) (diff s (act (torusK d L) v)) b)
  have hAC : First k (fun σ => act (convolve s) (phiDiff s a a' σ) b) :=
    first_of_u hak ha'k (fun v => act (convolve s) (diff s v) b)
  have hT1 : First k (fun σ => F.value σ 0 * highField s a a' σ b) :=
    first_mul _ _ hF0 hHF
  have hT2 : First k (fun σ => F.value σ 0 * act (convolve s) (phiDiff s a a' σ) b) :=
    first_mul _ _ hF0 hAC
  have hHfirst : First k (fun σ => F.value σ 0 * applyChain [Factor.conv s] ψ.value σ 0) := by
    have hfun : (fun σ => F.value σ 0 * applyChain [Factor.conv s] ψ.value σ 0)
        = fun σ => (1/2 : ℝ) * (F.value σ 0 * act (convolve s) (phiDiff s a a' σ) b) := by
      funext σ
      rw [hconvσ σ]
      ring
    rw [hfun]
    exact first_mul (fun _ => (1/2 : ℝ))
      (fun σ => F.value σ 0 * act (convolve s) (phiDiff s a a' σ) b) (fun _ _ _ => rfl) hT2

  have hsplit : expect p i B (fun σ => F.value σ 0 * row s a a' σ b)
      = expect p i B (fun σ => F.value σ 0 * highField s a a' σ b)
        + expect p i B (fun σ => F.value σ 0 * act (convolve s) (phiDiff s a a' σ) b) := by
    have hfun : (fun σ => F.value σ 0 * row s a a' σ b)
        = fun σ => F.value σ 0 * highField s a a' σ b
            + F.value σ 0 * act (convolve s) (phiDiff s a a' σ) b := by
      funext σ
      rw [hdec σ]
      ring
    rw [hfun]
    exact hLaw.add k _ _ hT1 hT2

  have hsc : expect p i B (fun σ => F.value σ 0 * act (convolve s) (phiDiff s a a' σ) b)
      = 2 * expect p i B (fun σ => F.value σ 0 * applyChain [Factor.conv s] ψ.value σ 0) := by
    have hfun : (fun σ => F.value σ 0 * act (convolve s) (phiDiff s a a' σ) b)
        = fun σ => 2 * (F.value σ 0 * applyChain [Factor.conv s] ψ.value σ 0) := by
      funext σ
      rw [hconvσ σ]
      ring
    rw [hfun]
    exact hLaw.scale k 2 (fun σ => F.value σ 0 * applyChain [Factor.conv s] ψ.value σ 0) hHfirst

  have hshift : ∀ σ, (crShift b s a a').field σ 0 = highField s a a' σ b := by
    intro σ
    show highField s a a' σ (0 + b) = highField s a a' σ b
    rw [zero_add]
  have hpin1 : pinnedPair p i B F [] (crShift b s a a').field
      = expect p i B (fun σ => F.value σ 0 * highField s a a' σ b) := by
    show expect p i B (fun σ => F.value σ 0 * applyChain ([] : Chain d L) (crShift b s a a').field σ 0)
      = expect p i B (fun σ => F.value σ 0 * highField s a a' σ b)
    congr 1
    funext σ
    simp only [applyChain_nil_apply, hshift]
  have hpin2 : (crNode s ψ).pin p i B F
      = expect p i B (fun σ => F.value σ 0 * applyChain [Factor.conv s] ψ.value σ 0) := rfl
  rw [hsplit, hsc, hpin1, hpin2]

end Parisi.ComparisonRecursion.Proofs
