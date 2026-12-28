module
public import Parisi.LocalChain.Statements.Rows

namespace Parisi.LocalChain.Proofs

open Parisi.Spatial

private theorem u_flipped_reflect {d : Dim} {L : Side} (σ : Config d L)
    (r y : Torus d L) (a b : ℕ) :
    u (Parisi.Spatial.flipped σ r) a b y = u σ a b (r - y) := by
  simp only [u, Parisi.Spatial.flipped]

public theorem LCRowValue : Parisi.LCRowValueStatement := by
  unfold Parisi.LCRowValueStatement
  intro hSite hWS hK hTrans hSign d L s a b

  have hsite : ∀ (t : Torus d L) (σ : Config d L) (x : Torus d L),
      (lcSite a b t).value σ x = u σ a b (x + t) :=
    fun t σ x => (hSite (d := d) (L := L) a b 0 0 t).2.2 σ x

  have hval : ∀ (σ : Config d L) (x : Torus d L),
      (lcRowForm s a b).value σ x = ∑ z, lcRowCoeff s z * u σ a b (x + z) := by
    intro σ x
    show (lcWeighted 1 (lcRowCoeff s) (lcSite a b)).value σ x = _
    rw [(hWS (d := d) (L := L) 1 (lcRowCoeff s) (lcSite a b)).2 σ x]
    exact Finset.sum_congr rfl fun t _ => by rw [hsite t σ x]

  have hrow : (lcRowForm s a b).value = Parisi.Spatial.row s a b := by
    funext σ x
    rw [hval σ x]
    exact hTrans hK s a b σ x

  have hodd : ∀ (σ : Config d L) (x : Torus d L),
      (lcRowForm s a b).value (Parisi.Spatial.flipped σ (x + x + s)) x
        = -(lcRowForm s a b).value σ x := by
    intro σ x
    have e : ∀ z : Torus d L,
        u (Parisi.Spatial.flipped σ (x + x + s)) a b (x + z)
          = u σ a b (x + (s - z)) := by
      intro z
      rw [u_flipped_reflect, show x + x + s - (x + z) = x + (s - z) by abel]

    have key : ∑ z, lcRowCoeff s z * u σ a b (x + (s - z))
        = -∑ z, lcRowCoeff s z * u σ a b (x + z) := by
      calc ∑ z, lcRowCoeff s z * u σ a b (x + (s - z))
          = ∑ z, lcRowCoeff s (Equiv.subLeft s z)
              * u σ a b (x + (s - Equiv.subLeft s z)) :=
            ((Equiv.subLeft s).sum_comp
              (fun z => lcRowCoeff s z * u σ a b (x + (s - z)))).symm
        _ = ∑ z, -(lcRowCoeff s z * u σ a b (x + z)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Equiv.subLeft_apply, sub_sub_cancel, hSign hK s z, neg_mul]
        _ = -∑ z, lcRowCoeff s z * u σ a b (x + z) := by
            rw [Finset.sum_neg_distrib]
    rw [hval (Parisi.Spatial.flipped σ (x + x + s)) x, hval σ x]
    simp only [e]
    exact key
  exact ⟨hrow, fun σ x => hodd σ x⟩

public theorem _root_.Parisi.LCRowValue : Parisi.LCRowValueStatement :=
  Parisi.LocalChain.Proofs.LCRowValue

end Parisi.LocalChain.Proofs
