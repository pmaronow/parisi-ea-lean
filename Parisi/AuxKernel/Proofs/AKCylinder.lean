module
public import Parisi.AuxKernel.Statements.Transport

namespace Parisi.AuxKernel.Proofs

open Parisi

private def akExt {d : Dim} {L : Side} {n : ℕ} (t : Fin n → Spin (Torus d L)) :
    ℕ → Spin (Torus d L) :=
  fun i => if h : i < n then t ⟨i, h⟩ else fun _ => true

private def akRestr {d : Dim} {L : Side} (n : ℕ) (σ : ℕ → Spin (Torus d L)) :
    Fin n → Spin (Torus d L) :=
  fun j => σ j.val

private theorem ak_ext_restr {d : Dim} {L : Side} (n : ℕ) (σ : ℕ → Spin (Torus d L)) :
    ∀ i < n, σ i = akExt (akRestr n σ) i := by
  intro i hi
  simp [akExt, akRestr, hi]

private theorem ak_restr_measurable {d : Dim} {L : Side} (n : ℕ) :
    Measurable (fun σ : ℕ → Spin (Torus d L) => akRestr n σ) := by
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_pi_apply j.val

private theorem ak_main {d : Dim} {L : Side} (n : ℕ) (F : (ℕ → Spin (Torus d L)) → ℝ)
    (hF : ∀ σ τ : ℕ → Spin (Torus d L), (∀ i < n, σ i = τ i) → F σ = F τ) :
    Measurable F ∧ ∃ C : ℝ, ∀ σ, |F σ| ≤ C := by
  set G : (Fin n → Spin (Torus d L)) → ℝ := fun t => F (akExt t) with hGdef
  have hfac : ∀ σ, F σ = G (akRestr n σ) := fun σ => hF σ _ (ak_ext_restr n σ)
  have hfac' : F = fun σ => G (akRestr n σ) := funext hfac
  constructor
  · rw [hfac']
    exact (measurable_of_countable G).comp (ak_restr_measurable n)
  · obtain ⟨C, hC⟩ := (Set.finite_range fun t => |G t|).bddAbove
    refine ⟨C, fun σ => ?_⟩
    rw [hfac σ]
    exact hC (Set.mem_range_self (f := fun t => |G t|) (akRestr n σ))

public theorem AKCylinder : Parisi.AKCylinderStatement := by
  unfold Parisi.AKCylinderStatement
  intro d L n F hF
  exact ak_main n F hF

end Parisi.AuxKernel.Proofs
