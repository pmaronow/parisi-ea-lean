module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial Parisi.Contracts

private noncomputable def unitForm (d : Dim) (L : Side) : Form d L :=
  ⟨0, [⟨1, ∅, fun _ => 1⟩]⟩

private theorem unitForm_value (d : Dim) (L : Side) (σ : Config d L) (x : Torus d L) :
    (unitForm d L).value σ x = 1 := by
  simp [unitForm, Form.value]

private theorem unitForm_valid (d : Dim) (L : Side) (n R : ℕ) :
    (unitForm d L).Valid n R := by
  unfold Form.Valid
  intro a ha
  have h : a = ⟨1, ∅, fun _ => 1⟩ := by simpa [unitForm] using ha
  subst h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [UnitTest]
  · simp [AtSites]
  · simp [unitForm]
  · intro x hx
    simp at hx

private theorem unitForm_small (d : Dim) (L : Side) (n R : ℕ) :
    (unitForm d L).Small n R := by
  unfold Form.Small
  refine ⟨unitForm_valid d L n R, ?_⟩
  simp [unitForm, Form.mass]

private theorem unitForm_even (d : Dim) (L : Side) (r : Torus d L) :
    IsEven r (unitForm d L).value := by
  unfold IsEven
  intro σ x
  simp only [unitForm_value]

private theorem strip_of_starts {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ)
    (hJ : chainOK J r n R) (hs : starts J) :
    ∃ (A : Form d L) (M : Chain d L), A.Small n R ∧ IsEven r A.value ∧
      chainOK M r n R ∧ starts M ∧ len M = len J ∧ A.width + chainWidth M = chainWidth J ∧
      (starts J → M = J) ∧ (ends J → ends M) ∧
      ∀ σ q x y, matrix J σ q x y = A.value σ x * matrix M σ q x y :=
  ⟨unitForm d L, J, unitForm_small d L n R, unitForm_even d L r, hJ, hs, rfl,
    by simp [unitForm], fun _ => rfl, fun h => h,
    fun σ q x y => by rw [unitForm_value, one_mul]⟩

private theorem chainOK_head {d : Dim} {L : Side} {C : Form d L} {J : Chain d L}
    {r : Torus d L} {n R : ℕ} (h : chainOK (Factor.mult C :: J) r n R) :
    C.Small n R ∧ IsEven r C.value := by
  unfold chainOK at h
  exact h C (by simp)

private theorem chainOK_tail {d : Dim} {L : Side} {C : Form d L} {J : Chain d L}
    {r : Torus d L} {n R : ℕ} (h : chainOK (Factor.mult C :: J) r n R) :
    chainOK J r n R := by
  unfold chainOK at h ⊢
  intro D hD
  exact h D (by simp [hD])

private theorem len_mult_cons {d : Dim} {L : Side} (C : Form d L) (J : Chain d L) :
    len (Factor.mult C :: J) = len J := by
  simp [len]

private theorem chainWidth_mult_cons {d : Dim} {L : Side} (C : Form d L) (J : Chain d L) :
    chainWidth (Factor.mult C :: J) = C.width + chainWidth J := by
  simp [chainWidth, factorWidth]

private theorem matrix_mult_cons {d : Dim} {L : Side} (C : Form d L) (J : Chain d L)
    (σ : Config d L) (q : Bool) :
    matrix (Factor.mult C :: J) σ q = mul (diag (C.value σ)) (matrix J σ q) := rfl

private theorem ends_of_ends_mult_cons {d : Dim} {L : Side} (C : Form d L) (J : Chain d L) :
    ends (Factor.mult C :: J) → ends J := by
  unfold ends
  rw [List.reverse_cons]
  generalize J.reverse = l
  intro h
  cases l with
  | nil => simp_all [starts]
  | cons f rest => cases f <;> simp_all [starts]

private theorem strip_all {d : Dim} {L : Side}
    (hDiag : Parisi.LCNormDiagMulStatement)
    (hSums : Parisi.LCFormProductSumsStatement)
    (hSmall : Parisi.LCFormSmallProductStatement)
    (r : Torus d L) (n R : ℕ) :
    ∀ J : Chain d L, chainOK J r n R →
      ∃ (A : Form d L) (M : Chain d L), A.Small n R ∧ IsEven r A.value ∧
        chainOK M r n R ∧ starts M ∧ len M = len J ∧ A.width + chainWidth M = chainWidth J ∧
        (starts J → M = J) ∧ (ends J → ends M) ∧
        ∀ σ q x y, matrix J σ q x y = A.value σ x * matrix M σ q x y := by
  unfold Parisi.LCNormDiagMulStatement at hDiag
  unfold Parisi.LCFormProductSumsStatement at hSums
  unfold Parisi.LCFormSmallProductStatement at hSmall
  intro J
  induction J with
  | nil => intro hJ; exact strip_of_starts [] r n R hJ (by simp [starts])
  | cons f J ih =>
    intro hJ
    cases f with
    | conv s => exact strip_of_starts _ r n R hJ (by simp [starts])
    | mult C =>
      obtain ⟨hCS, hCE⟩ := chainOK_head hJ
      obtain ⟨A', M', hA'S, hA'E, hM'OK, hM'st, hM'len, hM'w, -, hM'ends, hmat⟩ :=
        ih (chainOK_tail hJ)
      refine ⟨lcTimes C A', M', (hSmall C A' n R hCS hA'S).1,
        ((hSmall C A' n R hCS hA'S).2 r hCE).2 hA'E, hM'OK, hM'st, ?_, ?_, ?_, ?_, ?_⟩
      · rw [len_mult_cons]
        exact hM'len
      · rw [chainWidth_mult_cons]
        show C.width + A'.width + chainWidth M' = C.width + chainWidth J
        omega
      · intro h
        simp [starts] at h
      · intro h
        exact hM'ends (ends_of_ends_mult_cons C J h)
      · intro σ q x y
        rw [matrix_mult_cons, hDiag, hmat σ q x y, (hSums C A').2 σ x]
        ring

public theorem LCStripStep : Parisi.LCStripStepStatement := by
  unfold Parisi.LCStripStepStatement Parisi.LCStripStatement
  intro hDiag hSums hSmall d L J r n R hJ
  exact strip_all hDiag hSums hSmall r n R J hJ

end Parisi.LocalChain.Proofs

public theorem Parisi.LCStripStep : Parisi.LCStripStepStatement :=
  Parisi.LocalChain.Proofs.LCStripStep
