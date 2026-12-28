module
public import Parisi.Spatial.Fields
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

section
variable {d : Dim} {L : Side}

def lcScale (c : ℝ) (F : Form d L) : Form d L :=
  ⟨F.width, F.atoms.map fun a => { a with scalar := c * a.scalar }⟩

def lcAdd (F G : Form d L) : Form d L :=
  ⟨max F.width G.width, F.atoms ++ G.atoms⟩

def lcPair (a b : Atom d L) : Atom d L :=
  ⟨a.scalar * b.scalar, a.offsets ∪ b.offsets, fun σ => a.test σ * b.test σ⟩

def lcTimes (F G : Form d L) : Form d L :=
  ⟨F.width + G.width, F.atoms.flatMap fun a => G.atoms.map (lcPair a)⟩

def lcPull (p : Torus d L → Torus d L) (F : Form d L) : Form d L :=
  ⟨F.width, F.atoms.map fun a =>
    ⟨a.scalar, a.offsets.image p, fun σ => a.test fun i z => σ i (p z)⟩⟩

def lcShift (b : Torus d L) (F : Form d L) := lcPull (b + ·) F

def lcFlip (r : Torus d L) (F : Form d L) := lcPull (r - ·) F

def lcSwap (b c : Torus d L) (F : Form d L) := lcPull (Equiv.swap b c) F

def lcProject (odd : Bool) (r : Torus d L) (F : Form d L) : Form d L :=
  lcAdd (lcScale (1/2) F) (lcScale (if odd then -(1/2) else 1/2) (lcFlip r F))

def lcNormalize (F : Form d L) := lcScale F.mass⁻¹ F

def lcWeighted (W : ℕ) (c : Vec d L) (G : Torus d L → Form d L) : Form d L :=
  ⟨W, Finset.univ.toList.flatMap fun t =>
    if c t = 0 then [] else (lcScale (c t) (G t)).atoms⟩

end

def LCFormBoundStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (n R : ℕ), F.Valid n R →
    ∀ σ x, |F.value σ x| ≤ F.mass

def LCFormScaleStatement : Prop :=
  ∀ {d : Dim} {L : Side} (c : ℝ) (F : Form d L),
    (∀ n R, F.Valid n R → (lcScale c F).Valid n R) ∧
    (lcScale c F).mass = |c| * F.mass ∧
    ∀ σ x, (lcScale c F).value σ x = c * F.value σ x

def LCFormAddStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F G : Form d L),
    (∀ n R, F.Valid n R → G.Valid n R → (lcAdd F G).Valid n R) ∧
    (lcAdd F G).mass = F.mass + G.mass ∧
    ∀ σ x, (lcAdd F G).value σ x = F.value σ x + G.value σ x

def LCFormProductSitesStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F G : Form d L) (n R : ℕ),
    F.Valid n R → G.Valid n R → (lcTimes F G).Valid n R

def LCFormProductSumsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F G : Form d L),
    (lcTimes F G).mass = F.mass * G.mass ∧
    ∀ σ x, (lcTimes F G).value σ x = F.value σ x * G.value σ x

def LCFormPullStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (p : Torus d L → Torus d L),
    (lcPull p F).mass = F.mass ∧
    (∀ σ x, (lcPull p F).value σ x =
      (F.atoms.map fun a => a.scalar * a.test (fun i z => σ i (x + p z))).sum) ∧
    ∀ n R S, F.Valid n R → (∀ z, radius z ≤ R → radius (p z) ≤ S) →
      (lcPull p F).Valid n S

def LCFormMoveStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (b c : Torus d L) (σ : Config d L) x,
    (lcShift b F).value σ x = F.value σ (x+b) ∧
    (lcFlip b F).value σ x = F.value (flipped σ (x+x+b)) x ∧
    (lcSwap b c F).value σ x = swapTest (x+b) (x+c) (fun τ => F.value τ x) σ

def LCFormMoveStepStatement : Prop :=
  LCFormPullStatement → LCFormMoveStatement

def LCFormRadiusStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (n R : ℕ), F.Valid n R →
    ∀ b c : Torus d L,
      (lcShift b F).Valid n (radius b + R) ∧
      (lcFlip b F).Valid n (radius b + R) ∧
      (lcSwap b c F).Valid n (max R (max (radius b) (radius c)))

def LCFormRadiusStepStatement : Prop :=
  LCFormPullStatement → GeometryStatement → LCFormRadiusStatement

def LCFormNormalizeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (n R : ℕ), F.Valid n R →
    (lcNormalize F).Small n R ∧
    ∀ σ x, F.value σ x = F.mass * (lcNormalize F).value σ x

def LCFormNormalizeStepStatement : Prop :=
  LCFormBoundStatement → LCFormScaleStatement → LCFormNormalizeStatement

def LCFormProjectionStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F : Form d L) (n R : ℕ), F.Valid n R →
    ∀ r : Torus d L, ∀ o : Bool,
    let G := lcProject o r F
    G.Valid n (radius r + R) ∧ G.mass = F.mass ∧
    (∀ σ x, G.value σ x =
      (F.value σ x + (if o then -1 else 1) * F.value (flipped σ (x+x+r)) x) / 2) ∧
    (if o then IsOdd r G.value else IsEven r G.value)

def LCFormProjectionStepStatement : Prop :=
  LCFormScaleStatement → LCFormAddStatement → LCFormPullStatement →
  LCFormMoveStatement → LCFormRadiusStatement → LCFormProjectionStatement

def LCFormWeightedSitesStatement : Prop :=
  ∀ {d : Dim} {L : Side} (W n R : ℕ) (c : Vec d L) (G : Torus d L → Form d L),
    (∀ t, c t ≠ 0 → (G t).Valid n R ∧ (G t).width ≤ W) →
      (lcWeighted W c G).Valid n R

def LCFormWeightedSitesStepStatement : Prop :=
  LCFormScaleStatement → LCFormWeightedSitesStatement

def LCFormWeightedSumsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (W : ℕ) (c : Vec d L) (G : Torus d L → Form d L),
    (lcWeighted W c G).mass = ∑ t, |c t| * (G t).mass ∧
    ∀ σ x, (lcWeighted W c G).value σ x = ∑ t, c t * (G t).value σ x

def LCFormWeightedSumsStepStatement : Prop :=
  LCFormScaleStatement → LCFormWeightedSumsStatement

def LCFormSmallProductStatement : Prop :=
  ∀ {d : Dim} {L : Side} (F G : Form d L) (n R : ℕ), F.Small n R → G.Small n R →
    (lcTimes F G).Small n R ∧
    ∀ r, IsEven r F.value →
      (IsOdd r G.value → IsOdd r (lcTimes F G).value) ∧
      (IsEven r G.value → IsEven r (lcTimes F G).value)

def LCFormSmallProductStepStatement : Prop :=
  LCFormProductSitesStatement → LCFormProductSumsStatement → LCFormSmallProductStatement

def LCFormLeavesStatement : Prop :=
  LCFormBoundStatement ∧ LCFormScaleStatement ∧ LCFormAddStatement ∧
  LCFormProductSitesStatement ∧ LCFormProductSumsStatement ∧ LCFormPullStatement ∧
  LCFormMoveStepStatement ∧ LCFormRadiusStepStatement ∧ LCFormNormalizeStepStatement ∧
  LCFormProjectionStepStatement ∧ LCFormWeightedSitesStepStatement ∧
  LCFormWeightedSumsStepStatement ∧ LCFormSmallProductStepStatement

def LCFormsStatement : Prop :=
  LCFormBoundStatement ∧ LCFormScaleStatement ∧ LCFormAddStatement ∧
  LCFormProductSitesStatement ∧ LCFormProductSumsStatement ∧ LCFormPullStatement ∧
  LCFormMoveStatement ∧ LCFormRadiusStatement ∧ LCFormNormalizeStatement ∧
  LCFormProjectionStatement ∧ LCFormWeightedSitesStatement ∧ LCFormWeightedSumsStatement ∧
  LCFormSmallProductStatement

end Parisi
