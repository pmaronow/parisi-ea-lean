module
public import Parisi.GramUniqueness.Statements.Uniqueness
public import Parisi.GramUniqueness.Assembly.Transfer
public import Parisi.GramUniqueness.Assembly.Recovery

public section
namespace Parisi.GramUniqueness
open Parisi.Contracts

theorem ipInput_of_realPivot (pivot : RealPivotStatement) : IPInputStatement := by
  intro gram P hP
  obtain ⟨hs, hd⟩ := symmetryDiagonal P hP
  exact ⟨pivot P hP.1 (gram.1 P hP.2.2), hs,
    (gram.2 P hP).mono fun _ hR => hR.2, hd⟩

theorem realBlocks_of_ip (inputs : IPInputStatement) (ip : IPBlocksStatement) :
    RealBlocksStatement := by
  intro gram P Q hP hQ hp
  exact ip measurable_realArray P Q (inputs gram P hP) (inputs gram Q hQ) (realPair P Q hp)

theorem allBlocks_of_realBlocks (real : RealBlocksStatement) (back : SignedReturnStatement) :
    AllBlocksStatement := by
  intro gram P Q hP hQ hp n
  exact back P Q n (real gram P Q hP hQ hp n)

theorem gramUniqueness_of_blocks (blocks : AllBlocksStatement)
    (determine : BlocksDetermineStatement) (gram : GramDuplicationStatement) :
    GramUniquenessStatement := by
  intro P Q hP hQ hp
  exact determine P Q (blocks gram P Q hP hQ hp)

end Parisi.GramUniqueness
