module
public import Parisi.GrowingComparison.Statements.Close

namespace Parisi.GrowingComparison.Proofs

private theorem first_mul_two {d : Parisi.Dim} {L : Parisi.Side}
    (F G : Parisi.Spatial.Test d L)
    (hF : Parisi.Spatial.First 2 F) (hG : Parisi.Spatial.First 2 G) :
    Parisi.Spatial.First 2 (fun σ => F σ * G σ) := by
  intro σ τ h
  show F σ * G σ = F τ * G τ
  rw [hF σ τ h, hG σ τ h]

private theorem first_add_two {d : Parisi.Dim} {L : Parisi.Side}
    (F G : Parisi.Spatial.Test d L)
    (hF : Parisi.Spatial.First 2 F) (hG : Parisi.Spatial.First 2 G) :
    Parisi.Spatial.First 2 (fun σ => F σ + G σ) := by
  intro σ τ h
  show F σ + G σ = F τ + G τ
  rw [hF σ τ h, hG σ τ h]

public theorem gcExpand : Parisi.gcExpandStatement := by
  unfold Parisi.gcExpandStatement
  intro p d L i B hE hFields hsplit
  obtain ⟨hGrad, hLo, hH⟩ := hFields

  have h1 : Parisi.Spatial.First 2 (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0) :=
    first_mul_two _ _ hLo hGrad
  have h2 : Parisi.Spatial.First 2 (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0) :=
    first_mul_two _ _ hLo hH
  have h3 : Parisi.Spatial.First 2 (fun σ => Parisi.Spatial.gradHi d L σ 0 ^ 2) := by
    intro σ τ h
    have e : Parisi.Spatial.gradHi d L σ 0 = Parisi.Spatial.gradHi d L τ 0 := hH σ τ h
    show Parisi.Spatial.gradHi d L σ 0 ^ 2 = Parisi.Spatial.gradHi d L τ 0 ^ 2
    rw [e]

  have key : ∀ σ, Parisi.Spatial.grad d L σ 0 ^ 2 =
      (Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0
        + Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0)
      + Parisi.Spatial.gradHi d L σ 0 ^ 2 := by
    intro σ
    rw [hsplit σ]
    ring
  have hfun : (fun σ => Parisi.Spatial.grad d L σ 0 ^ 2) =
      (fun σ => (Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0
        + Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0)
        + Parisi.Spatial.gradHi d L σ 0 ^ 2) :=
    funext key
  have eAdd1 : Parisi.Spatial.expect p i B
      (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0
        + Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0) =
      Parisi.Spatial.expect p i B (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0)
      + Parisi.Spatial.expect p i B (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0) :=
    hE.add i B (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0)
      (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0) h1 h2
  have eAdd2 : Parisi.Spatial.expect p i B
      (fun σ => (Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0
        + Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0)
        + Parisi.Spatial.gradHi d L σ 0 ^ 2) =
      Parisi.Spatial.expect p i B
        (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0
          + Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0)
      + Parisi.Spatial.expect p i B
        (fun σ => Parisi.Spatial.gradHi d L σ 0 ^ 2) :=
    hE.add i B
      (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0
        + Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0)
      (fun σ => Parisi.Spatial.gradHi d L σ 0 ^ 2)
      (first_add_two _ _ h1 h2) h3
  show Parisi.Spatial.expect p i B (fun σ => Parisi.Spatial.grad d L σ 0 ^ 2)
    = Parisi.Spatial.expect p i B
        (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.grad d L σ 0)
      + Parisi.Spatial.expect p i B
        (fun σ => Parisi.Spatial.gradLo d L σ 0 * Parisi.Spatial.gradHi d L σ 0)
      + Parisi.Spatial.expect p i B
        (fun σ => Parisi.Spatial.gradHi d L σ 0 ^ 2)
  rw [hfun, eAdd2, eAdd1]

end Parisi.GrowingComparison.Proofs
