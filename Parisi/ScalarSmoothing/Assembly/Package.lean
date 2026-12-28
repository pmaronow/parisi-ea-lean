module
public import Parisi.ScalarSmoothing.Statements.Results
public import Parisi.ScalarSmoothing.Assembly.Grid
public import Parisi.ScalarSmoothing.Assembly.Terminal
public import Parisi.ScalarSmoothing.Assembly.Comparison
public import Parisi.Packages.Interface

public section
namespace Parisi.ScalarSmoothing

theorem recursion_of_leaves
    (growth : GrowthStatement) (mean : MeanIntegrableStatement)
    (moment : MomentIntegrableStatement) (lip : LipAdapterStatement)
    (tilt : TiltAdapterStatement) (shift : TranslationAdapterStatement)
    (compose : SemigroupAdapterStatement) (zero : ZeroAdapterStatement)
    (termLip : TerminalLipStatement) (top : TerminalAdapterStatement) :
    RecursionStatement := by
  have agree := agreement_of_adapter tilt
  have kernel := kernel_of_adapters growth mean moment lip
  exact ⟨kernel, milestone_of_adapters agree kernel.2.2.2.2 shift compose,
    terminalFacts_of_adapter agree termLip top, zeroVariance_of_adapter agree zero⟩

theorem smoothing_of_recursion (recursion : RecursionStatement) :
    Contracts.ScalarSmoothingStatement := by
  obtain ⟨kernel, milestone, terminal, zero⟩ := recursion
  have hi := lipIntegrable_of_kernel kernel
  refine ⟨terminal.2.2, ?_⟩
  intro θ hθ s hs f hf
  exact ⟨kernel.2.2.2.2 θ hθ s hs f hf, hi θ hθ s hs f hf,
    milestone.1 θ hθ s hs f hf, milestone.2 θ hθ s hs f hf, zero θ hθ f hf⟩

theorem supplement_of_recursion (recursion : RecursionStatement)
    (upper : UpperComparisonStatement) (cell : CellAdapterStatement)
    (insertGap : InsertAdapterStatement) (first : LeadingAdapterStatement) :
    SupplementStatement := by
  obtain ⟨kernel, milestone, terminal, zero⟩ := recursion
  have nested := nestedShift_of_steps kernel.2.2.2.2 milestone.1
  exact ⟨nested, topContribution_of_nested terminal nested, order_of_upper upper,
    contraction_of_upper upper, gridFacts_of_adapters cell insertGap first milestone.2 zero terminal.1⟩

theorem package_of_leaves
    (growth : GrowthStatement) (mean : MeanIntegrableStatement)
    (moment : MomentIntegrableStatement) (lip : LipAdapterStatement)
    (tilt : TiltAdapterStatement) (shift : TranslationAdapterStatement)
    (compose : SemigroupAdapterStatement) (zero : ZeroAdapterStatement)
    (termLip : TerminalLipStatement) (top : TerminalAdapterStatement) :
    Contracts.ScalarSmoothingPackageStatement :=
  fun _ => smoothing_of_recursion
    (recursion_of_leaves growth mean moment lip tilt shift compose zero termLip top)

end Parisi.ScalarSmoothing
