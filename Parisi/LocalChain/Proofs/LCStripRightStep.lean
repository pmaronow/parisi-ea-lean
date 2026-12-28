module
public import Parisi.LocalChain.Statements.Algebra

namespace Parisi.LocalChain.Proofs

public theorem LCStripRightStep : Parisi.LCStripRightStepStatement := by
  unfold Parisi.LCStripRightStepStatement Parisi.LCStripRightStatement
    Parisi.LCStripStatement Parisi.LCShapeStatement Parisi.LCReverseStatement
  intro hStrip hShape hRev d L hSpec J r n R hOK hStarts

  obtain ⟨-, -, -, hlenRJ, hwRJ, hokRJ, hendsJ⟩ := hShape J J r n R

  obtain ⟨A, M', hA, hAeven, hM'ok, hM'starts, hlenM', hwM', -, hendM', hmat⟩ :=
    hStrip J.reverse r n R (hokRJ.mpr hOK)

  obtain ⟨-, -, -, hlenRM, hwRM, hokRM, hendsM⟩ := hShape M' M' r n R
  have hendRJ : Parisi.Spatial.ends J.reverse := hendsJ.mpr hStarts
  have hendM : Parisi.Spatial.ends M' := hendM' hendRJ
  refine ⟨A, M'.reverse, hA, hAeven, hokRM.mpr hM'ok, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact hendM
  ·
    exact hendsM.mpr hM'starts
  · omega
  · omega
  · intro σ q x y
    have h1 := hRev J σ q (fun _ => hSpec) y x
    have h2 := hmat σ q y x
    have h3 := hRev M' σ q (fun _ => hSpec) x y
    rw [← h1, h2, h3]
    exact mul_comm _ _

end Parisi.LocalChain.Proofs

public theorem Parisi.LCStripRightStep : Parisi.LCStripRightStepStatement :=
  Parisi.LocalChain.Proofs.LCStripRightStep
