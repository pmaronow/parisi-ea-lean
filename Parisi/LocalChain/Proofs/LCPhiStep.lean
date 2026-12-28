module
public import Parisi.LocalChain.Statements.Rows

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem radius_zero_torus (d : Dim) (L : Side) :
    radius (0 : Torus d L) = 0 := by
  simp [radius, torusDist]

private theorem flipped_u {d : Dim} {L : Side} (σ : Config d L) (A : Torus d L)
    (a b : ℕ) (y : Torus d L) :
    u (flipped σ A) a b y = u σ a b (A - y) := rfl

public theorem LCPhiStep : Parisi.LCPhiStepStatement := by
  unfold Parisi.LCPhiStepStatement
  intro hsite hadd hscale _hgeom
  unfold Parisi.LCPhiStatement
  intro d L s a b n ha hb
  unfold Parisi.LCSingle
  obtain ⟨hv0, hm0, hval0⟩ := hsite a b n (radius s) (0 : Torus d L)
  obtain ⟨hvs, hms, hvals⟩ := hsite a b n (radius s) s
  have hr0 : radius (0 : Torus d L) ≤ radius s := by
    rw [radius_zero_torus]
    exact Nat.zero_le _
  have hV0 : (lcSite a b (0 : Torus d L)).Valid n (radius s) := hv0 ha hb hr0
  have hVs : (lcSite a b s).Valid n (radius s) := hvs ha hb le_rfl
  have hVsc : (lcScale (-1) (lcSite a b s)).Valid n (radius s) :=
    (hscale (-1) (lcSite a b s)).1 n (radius s) hVs
  have hValid : (lcPhiForm s a b).Valid n (radius s) :=
    (hadd (lcSite a b (0 : Torus d L)) (lcScale (-1) (lcSite a b s))).1 n (radius s) hV0 hVsc
  have hwidth : (lcPhiForm s a b).width = 1 := by
    simp [lcPhiForm, lcAdd, lcScale, lcSite]
  have hmass : (lcPhiForm s a b).mass = 2 := by
    unfold lcPhiForm
    rw [(hadd (lcSite a b (0 : Torus d L)) (lcScale (-1) (lcSite a b s))).2.1,
      (hscale (-1) (lcSite a b s)).2.1, hms, hm0]
    norm_num
  have hval : ∀ σ x, (lcPhiForm s a b).value σ x = u σ a b x - u σ a b (x + s) := by
    intro σ x
    unfold lcPhiForm
    rw [(hadd (lcSite a b (0 : Torus d L)) (lcScale (-1) (lcSite a b s))).2.2 σ x,
      (hscale (-1) (lcSite a b s)).2.2 σ x, hval0 σ x, hvals σ x, add_zero]
    ring
  have hphi : ∀ σ x, phiDiff s a b σ x = u σ a b x - u σ a b (x + s) := fun σ x => rfl
  have hvalEq : (lcPhiForm s a b).value = phiDiff s a b := by
    funext σ x
    exact (hval σ x).trans (hphi σ x).symm
  have hodd : IsOdd s (lcPhiForm s a b).value := by
    intro σ x
    simp only [hval]
    rw [flipped_u, flipped_u]
    have e1 : x + x + s - x = x + s := by abel
    have e2 : x + x + s - (x + s) = x := by abel
    rw [e1, e2]
    ring
  exact ⟨hValid, hwidth, hmass.le, hvalEq, hodd⟩

end Parisi.LocalChain.Proofs

public theorem Parisi.LCPhiStep : Parisi.LCPhiStepStatement :=
  Parisi.LocalChain.Proofs.LCPhiStep
