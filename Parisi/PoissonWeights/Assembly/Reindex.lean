module
public import Parisi.PoissonWeights.Statements.Reindex
public import Parisi.PoissonWeights.Assembly.Forest
public import Parisi.PoissonWeights.Assembly.Normalize

public section
open MeasureTheory OAI.IsingPerceptron
namespace Parisi.PoissonWeights
open Cascade

theorem path_of_step (hs : PathStepStatement) : PathStatement := by
  intro r
  induction r with
  | zero =>
    intro m ω α
    simp [leafMass, labeledLeafWeight]
  | succ r ih =>
    intro m ω α
    rw [hs r m ω α, ih]
    rfl

theorem total_of_path (hp : PathStatement) (ht : TotalAdapterStatement) : TotalStatement :=
  fun r m ω => ht r m ω (hp r m ω)

theorem leafLaw_of_atoms (hn : NormalizeStatement) (hp : PathStatement)
    (ht : TotalStatement) (ha : LabeledAtomStatement) (he : PushAtomsStatement) :
    LeafLawStatement := by
  intro r m ω h₀ htop
  apply he
  intro α
  rw [(hn r m).2 ω h₀ htop, hp, ht]
  rw [ht] at h₀ htop
  exact (ha r ω h₀ htop α).symm

theorem reindex_of_leaves
    (hAtom : WeightAtomStatement) (hCount : CountableLawStatement)
    (hMeas : AtomMeasurableStatement) (hPlace : PlaceBijectiveStatement)
    (hPi : ReindexPiStatement) (hRoot : SeparateRootStatement) (hRows : MapRowsStatement)
    (hJoin : JoinSplitStatement) (hSplit : SplitJoinStatement) (hUnpack : UnpackMeasurableStatement)
    (hStep : PathStepStatement) (hTotal : TotalAdapterStatement)
    (hLabel : LabeledAtomStatement) (hPush : PushAtomsStatement) :
    ReindexStatement := by
  have hn := normalize_of_atoms hAtom hCount hMeas massMeasurable
  have hs := splitForest_of_indices hPlace hPi flatten hRoot groupChildren hRows
  have hl := packLaw_of_step (packStep_of_split hs hRows arrivalAdapter)
  have hi := packEquiv_of_inverse (packInverse_of_split hJoin hSplit) hUnpack hl
  have hp := path_of_step hStep
  have ht := total_of_path hp hTotal
  exact ⟨hl, hi, hp, ht, hn, leafLaw_of_atoms hn hp ht hLabel hPush⟩

theorem pad_apply {r : ℕ} (m : Fin r → ℝ) (i : Fin r) : pad m i.val = m i := by
  simp [pad, i.isLt]

theorem rawLaw_of_reindex (he : ReindexStatement) (hf : ForgetAdapterStatement) :
    RawLawStatement :=
  fun r m => hf r m (pad m) (he.1 r m (pad m) (pad_apply m))

end Parisi.PoissonWeights
