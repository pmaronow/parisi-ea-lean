module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem applyChain_odd_of_admissible
    (hR : Parisi.LCReflectStatement) (hF : Parisi.LCFormReflectionStatement)
    {d : Dim} {L : Side} (hq : SpectrumFacts d L)
    (J : Chain d L) (F : Form d L) (r : Torus d L) (n R : ℕ)
    (hJ : chainOK J r n R) (hodd : IsOdd r F.value) :
    IsOdd r (applyChain J F.value) := by
  intro σ x
  show ∑ y, matrix J (flipped σ (x + x + r)) false x y * F.value (flipped σ (x + x + r)) y
      = -∑ y, matrix J σ false x y * F.value σ y
  have hx : x + x + r - r - x = x := by abel
  have key : ∀ y : Torus d L,
      matrix J (flipped σ (x + x + r)) false x y * F.value (flipped σ (x + x + r)) y
        = -(matrix J σ false x (x + x + r - r - y) * F.value σ (x + x + r - r - y)) := by
    intro y
    rw [hR J r n R hJ false (fun _ => hq) σ x y (x + x + r), hx,
      (hF F r).1 hodd σ y (x + x + r)]
    ring
  have hsub : ∑ y, matrix J σ false x (x + x + r - r - y) * F.value σ (x + x + r - r - y)
      = ∑ y, matrix J σ false x y * F.value σ y :=
    Equiv.sum_comp (Equiv.subLeft (x + x + r - r))
      (fun z => matrix J σ false x z * F.value σ z)
  rw [Finset.sum_congr rfl (fun y _ => key y), Finset.sum_neg_distrib, hsub]

public theorem LCApplyOddStep : Parisi.LCApplyOddStepStatement := by
  intro hR hF hS d L hq J F r n R hJ hodd
  have hrev : chainOK J.reverse r n R ↔ chainOK J r n R := (hS J [] r n R).2.2.2.2.2.1
  exact ⟨applyChain_odd_of_admissible hR hF hq J F r n R hJ hodd,
    applyChain_odd_of_admissible hR hF hq J.reverse F r n R (hrev.2 hJ) hodd⟩

end Parisi.LocalChain.Proofs

namespace Parisi

public theorem LCApplyOddStep : Parisi.LCApplyOddStepStatement :=
  Parisi.LocalChain.Proofs.LCApplyOddStep

end Parisi
