module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private lemma chainOK_mult_cons {d : Dim} {L : Side} (C : Form d L) (M : Chain d L)
    (r : Torus d L) (n R : ℕ) :
    chainOK (Factor.mult C :: M) r n R ↔ (C.Small n R ∧ IsEven r C.value) ∧ chainOK M r n R := by
  unfold chainOK
  constructor
  · intro h
    exact ⟨h C (by simp), fun C' hC' => h C' (by simp [hC'])⟩
  · rintro ⟨hC, hM⟩ C' hmem
    rcases List.mem_cons.1 hmem with h | h
    · cases h
      exact hC
    · exact hM C' h

private lemma len_mult_cons {d : Dim} {L : Side} (C : Form d L) (M : Chain d L) :
    len (Factor.mult C :: M) = len M := by
  simp [len]

private lemma chainWidth_mult_cons {d : Dim} {L : Side} (C : Form d L) (M : Chain d L) :
    chainWidth (Factor.mult C :: M) = C.width + chainWidth M := by
  simp [chainWidth, factorWidth]

private lemma matrix_mult_cons {d : Dim} {L : Side} (C : Form d L) (M : Chain d L)
    (σ : Config d L) (q : Bool) :
    matrix (Factor.mult C :: M) σ q = mul (diag (C.value σ)) (matrix M σ q) := rfl

public theorem LCMergeStep : Parisi.LCMergeStepStatement := by
  unfold Parisi.LCMergeStepStatement
  intro hShape hAppend hDiag hSums hSmall
  unfold Parisi.LCShapeStatement at hShape
  unfold Parisi.LCAppendStatement at hAppend
  unfold Parisi.LCNormDiagMulStatement at hDiag
  unfold Parisi.LCFormProductSumsStatement at hSums
  unfold Parisi.LCFormSmallProductStatement at hSmall
  unfold Parisi.LCMergeStatement
  intro d L J M A B r n R
  dsimp only
  intro hU
  obtain ⟨hlenU, hwU, hiffU, -⟩ := hShape J (Factor.mult A :: Factor.mult B :: M) r n R
  obtain ⟨hlenV, hwV, hiffV, -⟩ := hShape J (Factor.mult (Parisi.lcTimes A B) :: M) r n R
  obtain ⟨hJ, hX⟩ := hiffU.mp hU
  obtain ⟨⟨hA, hAe⟩, hBM⟩ := (chainOK_mult_cons A (Factor.mult B :: M) r n R).mp hX
  obtain ⟨⟨hB, hBe⟩, hM⟩ := (chainOK_mult_cons B M r n R).mp hBM
  obtain ⟨hABs, hABpar⟩ := hSmall A B n R hA hB
  have hABe : IsEven r (Parisi.lcTimes A B).value := (hABpar r hAe).2 hBe
  have hVk : chainOK (Factor.mult (Parisi.lcTimes A B) :: M) r n R :=
    (chainOK_mult_cons (Parisi.lcTimes A B) M r n R).mpr ⟨⟨hABs, hABe⟩, hM⟩
  have hsv : ∀ σ x, (Parisi.lcTimes A B).value σ x = A.value σ x * B.value σ x :=
    (hSums A B).2
  have ew : (Parisi.lcTimes A B).width = A.width + B.width := rfl
  refine ⟨hiffV.mpr ⟨hJ, hVk⟩, ?_, ?_, ?_⟩
  · rw [hlenV, hlenU]
    simp only [len_mult_cons]
  · rw [hwV, hwU]
    simp only [chainWidth_mult_cons, ew]
    omega
  · intro σ q
    have hkey : mul (diag ((Parisi.lcTimes A B).value σ)) (matrix M σ q) =
        mul (diag (A.value σ)) (mul (diag (B.value σ)) (matrix M σ q)) := by
      funext x y
      simp only [hDiag, hsv]
      ring
    rw [hAppend J (Factor.mult (Parisi.lcTimes A B) :: M) σ q,
      hAppend J (Factor.mult A :: Factor.mult B :: M) σ q]
    simp only [matrix_mult_cons]
    rw [hkey]

public theorem _root_.Parisi.LCMergeStep : Parisi.LCMergeStepStatement :=
  Parisi.LocalChain.Proofs.LCMergeStep

end Parisi.LocalChain.Proofs
