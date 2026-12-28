module
public import Parisi.WindowCoupling.Statements.Radius

namespace Parisi.WindowCoupling.Proofs

public theorem WCTwoSteps : Parisi.WCTwoStepsStatement := by
  unfold Parisi.WCTwoStepsStatement
  intro V D hD r s u v y z huy hvz huv hrs hyz
  obtain ⟨hzero, hsymm, htri, _⟩ := hD
  have hyu : D y u ≤ 1 := by
    rw [hsymm y u]
    exact huy
  have hpos : 1 ≤ D y z :=
    Nat.pos_of_ne_zero (fun h => hyz ((hzero y z).1 h))
  have h1 : D y z ≤ D y u + D u z := htri y u z
  have h2 : D u z ≤ D u v + D v z := htri u v z
  have h3nat : D y z ≤ D y u + D u v + D v z := by
    omega
  have h3 : (D y z : ℝ) ≤ (D y u : ℝ) + (D u v : ℝ) + (D v z : ℝ) := by
    exact_mod_cast h3nat
  have hyu' : (D y u : ℝ) ≤ 1 := by
    exact_mod_cast hyu
  have hvz' : (D v z : ℝ) ≤ 1 := by
    exact_mod_cast hvz
  unfold Parisi.Main.Near
  refine ⟨hpos, ?_⟩
  linarith

end Parisi.WindowCoupling.Proofs
