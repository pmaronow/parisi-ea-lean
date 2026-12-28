module
public import Parisi.GramDuplication.Assembly.Extension
public import Parisi.GramDuplication.Assembly.Geometry
public import Parisi.Packages.Interface

public section
namespace Parisi.GramDuplication
open Parisi.Contracts

theorem output_of_extension_geometry (extn : ExtendStatement) (geometry : GeometryStatement) :
    GramDuplicationStatement :=
  ⟨extn, geometry⟩

theorem package_of_leaves
    (zero : ZeroEventStatement) (rotate : RotateEventStatement) (copies : SwapSumStatement)
    (jointTest : JointTestStatement) (separateTest : SeparateTestStatement)
    (psd : BlockPSDStatement) (inj : InjectionStatement) (spread : SpreadStatement) :
    GramDuplicationPackageStatement := by
  intro _
  have ev := evaluation_of_tests jointTest separateTest
  have extn := extend_of_balance ev (balance_of_evaluation ev)
  have pivot := pivot_of_entry (entry_of_events zero rotate copies)
  have diag := diagonal_of_psd psd
  exact output_of_extension_geometry extn (geometry_of_pair_triple inj spread
    (pair_of_inputs extn pivot diag) (triple_of_inputs extn pivot diag))

end Parisi.GramDuplication
