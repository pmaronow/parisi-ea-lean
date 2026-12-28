module
public import Parisi.Regression.Statements.Tests

namespace Parisi.Regression.Proofs

open MeasureTheory Parisi.Local

private lemma regfm_cont_entry (C : ℝ) (a b : ℕ) :
    Continuous (fun R : Overlaps C => (R a b).val) :=
  continuous_subtype_val.comp ((continuous_apply b).comp (continuous_apply a))

private lemma regfm_cont_read {C : ℝ} {n : ℕ} {F : Test n} (hF : Continuous F) :
    Continuous (fun R : Overlaps C => readOff F (fun a b => (R a b).val)) := by
  unfold readOff
  exact hF.comp (continuous_pi fun k => regfm_cont_entry C k.val.1.val k.val.2.val)

private lemma regfm_clip_val {C : Radius} {x : ℝ} (hx : |x| ≤ C.val) :
    (clip C x).val = x := by
  have hx' : x ∈ Set.Icc (-C.val) C.val := abs_le.mp hx
  unfold clip
  rw [Set.projIcc_of_mem _ hx']

public theorem RegFullMean : Parisi.RegFullMeanStatement := by
  intro hP p C s n F M hF hR
  obtain ⟨hcont, -, hbd⟩ := hF
  obtain ⟨hrange, -⟩ := hR

  obtain ⟨-, -, -, -, hf, -, -, -, -⟩ := (hP p s.D.V s.D.K C s.D.valid s.bound).1 s.i
  let g : ContinuousMap (Overlaps C.val) ℝ :=
    ⟨fun R => readOff F (fun a b => (R a b).val), regfm_cont_read hcont⟩
  have hlaw : lawMean (fullLaw p C s.D.K s.i) F =
      average (profileEnsemble p s.D.K)
        (fun σ => readOff F (fun a b => (clip C (weighted (s.D.K s.i) σ a b)).val)) :=
    (hf g).1

  have hkey : ∀ σ : ℕ → Spin s.D.V,
      readOff F (fun a b => (clip C (weighted (s.D.K s.i) σ a b)).val) =
        readOff F (weighted (s.D.K s.i) σ) := by
    intro σ
    unfold readOff
    exact congrArg F (funext fun k => regfm_clip_val (hrange σ k.val.1.val k.val.2.val))
  have hmean : lawMean (fullLaw p C s.D.K s.i) F = fullMean p s.D.K s.i F := by
    rw [hlaw]
    exact congrArg (average (profileEnsemble p s.D.K)) (funext hkey)

  have hbound : ∀ R : Overlaps C.val, ‖readOff F (fun a b => (R a b).val)‖ ≤ M := by
    intro R
    rw [Real.norm_eq_abs]
    have hent : ∀ j : Pairs n, |(R j.val.1.val j.val.2.val).val| ≤ C.val :=
      fun j => abs_le.mpr (Set.mem_Icc.mp (R j.val.1.val j.val.2.val).2)
    exact hbd (fun j : Pairs n => (R j.val.1.val j.val.2.val).val) hent
  have hle : |lawMean (fullLaw p C s.D.K s.i) F| ≤ M := by
    have h2 := norm_integral_le_of_norm_le_const
      (f := fun R : Overlaps C.val => readOff F (fun a b => (R a b).val))
      (C := M) (μ := (fullLaw p C s.D.K s.i).toMeasure) (ae_of_all _ hbound)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
    exact h2
  refine ⟨hmean, ?_⟩
  show |fullMean p s.D.K s.i F| ≤ M
  rw [← hmean]
  exact hle

end Parisi.Regression.Proofs
