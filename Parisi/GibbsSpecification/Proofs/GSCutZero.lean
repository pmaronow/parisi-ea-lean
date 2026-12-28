module
public import Parisi.GibbsSpecification.Statements.Finite
public import Parisi.Vendor.Volume.SpinGlassOrder.CutoffTail

namespace Parisi.GibbsSpecification.Proofs

public theorem GSCutZero : Parisi.GSCutZeroStatement := by
  intro hR hRep p d A W f hf hC n hn hInj ω
  have hR' := hR
  unfold Parisi.GSRangeStatement at hR'
  obtain ⟨hCut, hMass⟩ := hR'.2.2 p d n hn ω

  have hIns : Parisi.gsInsert p d (Parisi.gsRepeat p (Parisi.gsSide n hn) ω) =
      (SpinGlass.cutoffDisorder SpinGlass.latticeRadius 1
          (SpinGlass.repeatDisorder (Parisi.gsPad p (Parisi.gsTorusStep d n) ω)),
        SpinGlass.repeatedGibbs (Parisi.gsPad p (Parisi.gsTorusStep d n) ω)) :=
    Prod.ext hCut.symm (hRep p d n hn ω).symm
  rw [hIns]

  change SpinGlass.cutoffResidual A 1 f
      (SpinGlass.repeatDisorder (Parisi.gsPad p (Parisi.gsTorusStep d n) ω),
        SpinGlass.repeatedGibbs (Parisi.gsPad p (Parisi.gsTorusStep d n) ω)) = 0

  have hbound := SpinGlass.cutoffResidual_repeat_le_deletedBondMass (d := d.val) (n := n) (R := 1)
    A W (by omega) hInj (Parisi.gsPad p (Parisi.gsTorusStep d n) ω) f hf hC
  have hzeroMass := hMass (A.image (SpinGlass.residue n))
  have hle : SpinGlass.cutoffResidual A 1 f
      (SpinGlass.repeatDisorder (Parisi.gsPad p (Parisi.gsTorusStep d n) ω),
        SpinGlass.repeatedGibbs (Parisi.gsPad p (Parisi.gsTorusStep d n) ω)) ≤ 0 := by
    linarith [hbound, hzeroMass]
  exact le_antisymm hle (abs_nonneg _)

end Parisi.GibbsSpecification.Proofs
