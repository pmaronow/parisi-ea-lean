module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem crp_move_zero (σ : Parisi.Spatial.Config d L) :
    Parisi.Spatial.move σ 0 = σ := by
  funext i z
  simp [Parisi.Spatial.move]

private theorem crp_abs_sign_mul (s t : Bool) :
    |Parisi.sign s * Parisi.sign t| ≤ 1 := by
  cases s <;> cases t <;> norm_num [Parisi.sign]

private theorem crp_phiDiff_apply (s x : Parisi.Torus d L) (a a' : ℕ)
    (σ : Parisi.Spatial.Config d L) :
    Parisi.Spatial.phiDiff s a a' σ x =
      Parisi.u σ a a' x - Parisi.u σ a a' (x + s) := rfl

private theorem crp_u_move (σ : Parisi.Spatial.Config d L) (x y : Parisi.Torus d L)
    (i j : ℕ) :
    Parisi.u (Parisi.Spatial.move σ x) i j y = Parisi.u σ i j (x + y) := rfl

private theorem crp_u_flip (σ : Parisi.Spatial.Config d L) (c y : Parisi.Torus d L)
    (i j : ℕ) :
    Parisi.u (Parisi.Spatial.flipped σ c) i j y = Parisi.u σ i j (c - y) := rfl

private theorem crp_u_atom_ok (n R a a' : ℕ) (ha : a < n) (ha' : a' < n)
    (x : Parisi.Torus d L) (hx : Parisi.Spatial.radius x ≤ R) :
    Parisi.Spatial.UnitTest (fun σ => Parisi.u σ a a' x) ∧
      Parisi.Spatial.AtSites n {x} (fun σ => Parisi.u σ a a' x) ∧
      ({x} : Finset (Parisi.Torus d L)).card ≤ 1 ∧
      ∀ y ∈ ({x} : Finset (Parisi.Torus d L)), Parisi.Spatial.radius y ≤ R := by
  refine ⟨?_, ?_, by simp, ?_⟩
  · unfold Parisi.Spatial.UnitTest
    intro σ
    unfold Parisi.u
    exact crp_abs_sign_mul _ _
  · unfold Parisi.Spatial.AtSites
    intro σ τ h
    have h1 := h a ha x (Finset.mem_singleton_self x)
    have h2 := h a' ha' x (Finset.mem_singleton_self x)
    simp only [Parisi.u, h1, h2]
  · intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact hx

private def crp_pairForm (a a' : ℕ) (b t : Parisi.Torus d L) (c1 c2 : ℝ) :
    Parisi.Spatial.Form d L :=
  { width := 1
    atoms :=
      [{ scalar := c1, offsets := {b}, test := fun σ => Parisi.u σ a a' b },
       { scalar := c2, offsets := {t}, test := fun σ => Parisi.u σ a a' t }] }

private theorem crp_pairForm_valid (n R a a' : ℕ) (ha : a < n) (ha' : a' < n)
    (b t : Parisi.Torus d L) (hb : Parisi.Spatial.radius b ≤ R)
    (ht : Parisi.Spatial.radius t ≤ R) (c1 c2 : ℝ) :
    (crp_pairForm a a' b t c1 c2).Valid n R := by
  unfold Parisi.Spatial.Form.Valid
  intro atm hm
  simp [crp_pairForm] at hm
  rcases hm with rfl | rfl
  · exact crp_u_atom_ok n R a a' ha ha' b hb
  · exact crp_u_atom_ok n R a a' ha ha' t ht

private theorem crp_pairForm_mass (a a' : ℕ) (b t : Parisi.Torus d L) (c1 c2 : ℝ) :
    (crp_pairForm a a' b t c1 c2).mass = |c1| + |c2| := by
  simp [crp_pairForm, Parisi.Spatial.Form.mass]

private theorem crp_pairForm_value (a a' : ℕ) (b t : Parisi.Torus d L) (c1 c2 : ℝ)
    (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    (crp_pairForm a a' b t c1 c2).value σ x =
      c1 * Parisi.u (Parisi.Spatial.move σ x) a a' b +
        c2 * Parisi.u (Parisi.Spatial.move σ x) a a' t := by
  simp [crp_pairForm, Parisi.Spatial.Form.value]

private theorem crp_part_a (n R a a' : ℕ) (ha : a < n) (ha' : a' < n)
    (b s : Parisi.Torus d L) (hb : Parisi.Spatial.radius b ≤ R)
    (hbs : Parisi.Spatial.radius (b + s) ≤ R) :
    Parisi.crRep n 1 R 2 (fun σ => Parisi.Spatial.phiDiff s a a' σ b) := by
  unfold Parisi.crRep
  refine ⟨crp_pairForm a a' b (b + s) 1 (-1), ?_, ?_, ?_, ?_⟩
  · exact crp_pairForm_valid n R a a' ha ha' b (b + s) hb hbs 1 (-1)
  · simp [crp_pairForm]
  · rw [crp_pairForm_mass]
    norm_num
  · intro σ
    rw [crp_pairForm_value, crp_move_zero]
    simp only [crp_phiDiff_apply]
    ring

private theorem crp_part_b (n R a a' : ℕ) (ha : a < n) (ha' : a' < n)
    (b s : Parisi.Torus d L) (hb : Parisi.Spatial.radius b ≤ R)
    (hbs : Parisi.Spatial.radius (b + s) ≤ R) :
    ∃ ψ : Parisi.Spatial.Form d L, ψ.Small n R ∧ ψ.width = 1 ∧
      Parisi.Spatial.IsOdd (b + b + s) ψ.value ∧
      ∀ σ x, ψ.value σ x = Parisi.Spatial.phiDiff s a a' σ (x + b) / 2 := by
  have hv := crp_pairForm_valid n R a a' ha ha' b (b + s) hb hbs (1 / 2) (-1 / 2)
  have hm : (crp_pairForm a a' b (b + s) (1 / 2) (-1 / 2)).mass ≤ 1 := by
    rw [crp_pairForm_mass]
    norm_num
  have hs : (crp_pairForm a a' b (b + s) (1 / 2) (-1 / 2)).Small n R := by
    unfold Parisi.Spatial.Form.Small
    exact ⟨hv, hm⟩
  have hval : ∀ (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L),
      (crp_pairForm a a' b (b + s) (1 / 2) (-1 / 2)).value σ x =
        Parisi.Spatial.phiDiff s a a' σ (x + b) / 2 := by
    intro σ x
    rw [crp_pairForm_value, crp_u_move, crp_u_move, crp_phiDiff_apply,
      ← add_assoc x b s]
    ring
  refine ⟨crp_pairForm a a' b (b + s) (1 / 2) (-1 / 2), hs, rfl, ?_, hval⟩
  unfold Parisi.Spatial.IsOdd
  intro σ x
  have e1 : x + x + (b + b + s) - (x + b) = x + b + s := by abel
  have e2 : x + x + (b + b + s) - (x + b + s) = x + b := by abel
  rw [hval, hval, crp_phiDiff_apply, crp_phiDiff_apply, crp_u_flip, crp_u_flip, e1, e2]
  ring

public theorem CRPhi : Parisi.CRPhiStatement := by
  unfold Parisi.CRPhiStatement
  intro d L n R a a' b s ha ha' hb hbs
  exact ⟨crp_part_a n R a a' ha ha' b s hb hbs, crp_part_b n R a a' ha ha' b s hb hbs⟩

end Parisi.ComparisonRecursion.Proofs
