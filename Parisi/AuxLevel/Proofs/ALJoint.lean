module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

open Parisi.Spatial

private theorem alJoint_dist_le (d : Dim) (L : Side) (n : ℕ)
    (hlip : Parisi.alLip n d L) (H G : Parisi.ALTable d L) (x y : Vec d L) :
    dist (backward H 1 n x) (backward G 1 n y) ≤
      (1 + |Parisi.alN d L|) * dist ((H, x) : Parisi.ALTable d L × Vec d L) (G, y) := by
  have h1 := hlip H G x y
  have hA : ‖H - G‖ = dist H G := (dist_eq_norm H G).symm
  have hB : ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
  rw [hA, hB] at h1
  have hprod : dist ((H, x) : Parisi.ALTable d L × Vec d L) (G, y) =
      max (dist H G) (dist x y) := Prod.dist_eq
  rw [hprod, Real.dist_eq]
  have hA' : dist H G ≤ max (dist H G) (dist x y) := le_max_left _ _
  have hB' : dist x y ≤ max (dist H G) (dist x y) := le_max_right _ _
  have hB0 : 0 ≤ dist x y := dist_nonneg
  have hNB : Parisi.alN d L * dist x y ≤ |Parisi.alN d L| * max (dist H G) (dist x y) :=
    calc Parisi.alN d L * dist x y ≤ |Parisi.alN d L| * dist x y :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hB0
      _ ≤ |Parisi.alN d L| * max (dist H G) (dist x y) :=
          mul_le_mul_of_nonneg_left hB' (abs_nonneg _)
  rw [add_mul, one_mul]
  linarith

public theorem ALJoint : Parisi.ALJointStatement := by
  unfold Parisi.ALJointStatement
  intro d L n hlip
  refine LipschitzWith.continuous
    (LipschitzWith.of_dist_le_mul (K := ⟨1 + |Parisi.alN d L|, by positivity⟩) ?_)
  intro p q
  obtain ⟨H, x⟩ := p
  obtain ⟨G, y⟩ := q
  exact alJoint_dist_le d L n hlip H G x y

end Parisi.AuxLevel.Proofs
