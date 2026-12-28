module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

open Parisi Parisi.Spatial

private theorem lcHighReflect_high {d : Dim} {L : Side} (hP : IsProjection (high d L))
    (A x y : Torus d L) : high d L (A - x) (A - y) = high d L x y := by
  have htr := hP.2.2.2.1
  have hsym := hP.1
  have h1 := htr (A - x) (A - y) (x - A)
  rw [show (A - x) + (x - A) = 0 by abel, show (A - y) + (x - A) = x - y by abel] at h1
  have h2 := htr (x - y) 0 y
  rw [show (x - y) + y = x by abel, zero_add] at h2
  calc high d L (A - x) (A - y) = high d L 0 (x - y) := h1.symm
    _ = high d L (x - y) 0 := hsym 0 (x - y)
    _ = high d L x y := h2.symm

private theorem lcHighReflect_dist {d : Dim} {L : Side} (A x y : Torus d L) :
    torusDist (A - x) (A - y) = torusDist x y := by
  unfold torusDist
  apply Finset.sum_congr rfl
  intro i _
  have e1 : (A - x) i - (A - y) i = y i - x i := by
    simp only [Pi.sub_apply]; ring
  have e2 : (A - y) i - (A - x) i = x i - y i := by
    simp only [Pi.sub_apply]; ring
  rw [e1, e2]
  exact min_comm _ _

private theorem lcHighReflect_K {d : Dim} {L : Side} (A x y : Torus d L) :
    torusK d L (A - x) (A - y) = torusK d L x y := by
  simp only [torusK, lcHighReflect_dist]

public theorem LCHighReflect : Parisi.LCHighReflectStatement := by
  unfold Parisi.LCHighReflectStatement
  intro d L hP A
  exact ⟨Equiv.subLeft A, fun x => rfl,
    fun x y => lcHighReflect_high hP A x y,
    fun x y => lcHighReflect_K A x y⟩

end Parisi.LocalChain.Proofs
