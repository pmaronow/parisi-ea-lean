module
public import Parisi.TorusProfile.Statements.Bonds

namespace Parisi.TorusProfile.Proofs

open Parisi

public theorem tpCoverSteps : Parisi.tpCoverStepsStatement := by
  intro d L b hb x y hy
  have h : y ∈ (Finset.univ.image fun i : Axis d => x + axis i) ∪
      (Finset.univ.image fun i : Axis d => x - axis i) := hy
  rcases Finset.mem_union.mp h with h1 | h2
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    exact ⟨(x, i), hb (x, i)⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
    have hq : (b (x - axis i, i)).val = Sym2.mk (x - axis i) (x - axis i + axis i) :=
      hb (x - axis i, i)
    rw [sub_add_cancel] at hq
    exact ⟨(x - axis i, i), hq.trans Sym2.eq_swap⟩

end Parisi.TorusProfile.Proofs
