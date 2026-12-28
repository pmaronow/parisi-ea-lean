module
public import Parisi.GramUniqueness.Assembly.Uniqueness
public import Parisi.Packages.Interface

public section
namespace Parisi.GramUniqueness

theorem package_of_leaves (factor : CoordinateFactorStatement)
    (finite : FiniteLawsDetermineStatement) (clip : ClipBlockStatement)
    (pivot : RealPivotStatement) (ip : IPBlocksStatement) :
    Parisi.Contracts.GramUniquenessPackageStatement := by
  intro gram _weak
  have real := realBlocks_of_ip (ipInput_of_realPivot pivot) ip
  have blocks := allBlocks_of_realBlocks real (signedReturn_of_clipBlock clip)
  exact gramUniqueness_of_blocks blocks (blocksDetermine_of_finiteLaws factor finite) gram

end Parisi.GramUniqueness
