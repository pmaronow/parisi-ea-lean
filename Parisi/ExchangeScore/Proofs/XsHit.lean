module
public import Parisi.ExchangeScore.Statements.Rows

namespace Parisi.ExchangeScore.Proofs

open Parisi

private theorem sym2_mk_not_isDiag {V : Type} {x z : V} (h : x ≠ z) :
    ¬ (Sym2.mk x z).IsDiag :=
  fun hd => h (Sym2.mk_isDiag_iff.mp hd)

public theorem XsHit : Parisi.XsHitStatement := by
  intro d L x z hxz σ a b
  let e0 : Parisi.Edge (Parisi.Torus d L) := ⟨Sym2.mk x z, sym2_mk_not_isDiag hxz⟩
  have hsum : (∑ e, Parisi.xsHit x z e * (Parisi.edgeSign (σ a) e * Parisi.edgeSign (σ b) e)) =
      Parisi.xsHit x z e0 * (Parisi.edgeSign (σ a) e0 * Parisi.edgeSign (σ b) e0) := by
    apply Finset.sum_eq_single e0
    · intro e _ he
      have hne : e.val ≠ Sym2.mk x z := fun h => he (Subtype.ext h)
      simp [Parisi.xsHit, hne]
    · intro h
      exact absurd (Finset.mem_univ e0) h
  have hhit : Parisi.xsHit x z e0 = 1 := by
    simp [Parisi.xsHit, e0]
  rw [hsum, hhit, one_mul]
  simp only [Parisi.edgeSign, e0, Sym2.lift_mk]
  unfold Parisi.u
  ring

end Parisi.ExchangeScore.Proofs
