module
public import Parisi.Regression.Statements.Branch

namespace Parisi.Regression.Proofs

open MeasureTheory

private theorem regMarkInput_aux : Parisi.RegMarkInputStatement := by
  intro p C s n F ω l hEx hEq
  have hY : ∀ (x : Parisi.RegInput s.U) (τ : Parisi.RegSample s.U),
      Parisi.regBranchMark p s F ω l (Parisi.regOldMap p s (x, τ)) =
        Parisi.Local.branchTerm p s.D.K s.i F (if l then ω else 0) l x.2 τ :=
    fun x τ => hEq x.1 x.2 τ
  obtain ⟨h1, h2, h3⟩ := hEx l
  constructor
  · unfold Parisi.regNested
    simp only [hY]
    exact ⟨fun x => h1 x.1 x.2, fun z => h2 z, h3⟩
  · unfold Parisi.regBefore Parisi.regBranch Parisi.Local.coefficient
    simp only [hY]
    rfl

public theorem RegMarkInput : Parisi.RegMarkInputStatement := by
  exact regMarkInput_aux

end Parisi.Regression.Proofs
