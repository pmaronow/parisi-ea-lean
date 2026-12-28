module
public import Parisi.LocalChain.Statements.Offset
public import Parisi.Spatial.Interface

public section
namespace Parisi
open Contracts Spatial Filter

theorem LCOneStep_of_formula (formula : LCOneStepFormulaStatement)
    (convF : LCConvolutionStatement) (scaleF : LCFormScaleStatement) (pull : LCFormPullStatement)
    (moveF : LCFormMoveStatement) (radii : LCFormRadiusStatement) : LCOneStepStatement := by
  intro d L sp s b C n R h
  obtain ⟨valid, massEq, valueEq⟩ := scaleF (convolve s false 0 b) (lcShift b C)
  refine ⟨valid _ _ (radii C n R h.1 b b).1, rfl, ?_, ?_⟩
  · exact massEq.trans (congrArg (|convolve s false 0 b| * ·) (pull C (b + ·)).1)
  · intro σ x
    exact (valueEq σ x).trans ((congrArg (convolve s false 0 b * ·) (moveF C b b σ x).1).trans
      (formula convF sp s b C σ x).symm)

theorem LCWalkConv_of_advance (sites : LCAdvanceSitesStatement) (cost : LCAdvanceMassStatement)
    (value : LCAdvanceValueStatement) (form : LCFormsStatement)
    (rangeF : LCNormRangeStatement) (convF : LCConvolutionStatement) : LCWalkConvStatement := by
  obtain ⟨_, _, _, _, _, _, moveF, radii, _, _, ws, wv, _⟩ := form
  intro d L s J n R ih b
  have hl : len (.conv s :: J) = len J + 1 := by simp [len, Nat.add_comm]
  have hw : chainWidth (.conv s :: J) = chainWidth J := by simp [chainWidth, factorWidth]
  dsimp only [lcWalk]
  rw [hl, hw]
  refine ⟨?_, cost s b _ _ (lcWalk J) (fun t => (ih t).2.1), rfl, ?_⟩
  · rw [Nat.add_right_comm]
    exact sites ws radii rangeF s b _ n _ (lcWalk J) (fun t => ⟨(ih t).1, (ih t).2.2.1⟩)
  · exact value wv moveF convF s b _ (lcWalk J) (fun σ => matrix J σ true)
      (fun t => (ih t).2.2.2)

theorem LCOffset_of_steps (zero : LCConstantStatement) (base : LCWalkBaseStatement)
    (diagStep : LCWalkDiagStatement) (diagM : LCNormDiagMulStatement)
    (prodSites : LCFormProductSitesStatement) (prodSums : LCFormProductSumsStatement)
    (convStep : LCWalkConvStatement) : LCOffsetStatement := by
  intro d L J r n R
  induction J with
  | nil => exact fun _ => base zero d L n R
  | cons f J ih =>
    intro ok
    have tail := ih (fun C hc => ok C (List.mem_cons_of_mem f hc))
    cases f with
    | mult C => exact diagStep diagM prodSites prodSums C J n R (ok C List.mem_cons_self).1 tail
    | conv s => exact convStep s J n R tail

theorem LCRank_of_threshold (scalar : LCRankScalarStatement) (large : LCRankThresholdStatement)
    (sp : TorusSpectrumStatement) : LCRankStatement := by
  apply (large.and sp).mono
  intro d hd L
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, tail⟩ := hd.2 L
  exact Real.sqrt_le_iff.mpr ⟨one_div_nonneg.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _)),
    tail.trans (scalar _ hd.1.1 hd.1.2)⟩

theorem LCEntry_of_walk (bound : LCFormBoundStatement) (walk : LCOffsetStatement)
    (norm : LCNormStatement) (rank : LCRankStatement) (scalar : LCEntryScalarStatement) :
    LCEntryStatement := by
  apply (norm.and rank).mono
  intro d hd L J r n R ok hj
  have data := walk J r n R ok
  have massB (b : Torus d L) : (lcWalk J b).mass ≤ (2:ℝ)^(len J) / (4 * (d.val : ℝ)) := by
    simpa only [lcCap, hj.ne', ite_false] using (data b).2.1
  have c := scalar d.val (len J) (Nat.cast_pos.mpr d.property)
  constructor
  · intro σ x y
    apply c.2 _ _ _ (hd.2 L) ((hd.1 L J r n R ok).2 σ x y)
    have h := (bound (lcWalk J (y-x)) n _ (data (y-x)).1 σ x).trans (massB (y-x))
    rw [(data (y-x)).2.2.2 σ x, add_comm x (y-x), sub_add_cancel] at h
    exact h
  · intro b
    exact ⟨lcWalk J b, (data b).1, (massB b).trans c.1, (data b).2.2.1.le, (data b).2.2.2⟩

theorem LCChain_of_entry (sp : TorusSpectrumStatement) (splitF : LCSplitStatement)
    (reflectF : LCReflectStatement) (norm : LCNormStatement) (entry : LCEntryStatement) :
    LCChainStatement := by
  apply (sp.and (norm.and entry)).mono
  intro d hd L
  refine ⟨splitF (hd.1 L), ?_⟩
  intro J r n R ok
  obtain ⟨norms, err⟩ := hd.2.1 L J r n R ok
  refine ⟨reflectF J r n R ok false (fun _ => hd.1 L), norms, ?_⟩
  intro hj
  obtain ⟨absB, rep⟩ := hd.2.2 L J r n R ok hj
  exact ⟨fun σ x y => ⟨err σ x y, absB σ x y⟩, rep⟩

theorem LCOffsetOutput_of_leaves (h : LCOffsetLeavesStatement) (form : LCFormsStatement)
    (alg : LCAlgebraStatement) (diagM : LCNormDiagMulStatement)
    (rangeF : LCNormRangeStatement) (norm : LCNormStatement) (sp : TorusSpectrumStatement) :
    LCOffsetOutputStatement := by
  obtain ⟨zero, bare, formula, base, diagStep, sites, first, nextCap, cost, value,
    scalar, large, entryB, weightB, weights⟩ := h
  obtain ⟨_, convF, _, splitF, reflF, _⟩ := alg
  have cell := form
  obtain ⟨bound, scaleF, _, ps, pv, pull, moveF, radii, _, _, _, wv, _⟩ := cell
  have convStep : LCWalkConvStatement := LCWalkConv_of_advance sites (cost wv pull rangeF first nextCap)
    value form rangeF convF
  have walk : LCOffsetStatement := LCOffset_of_steps zero base diagStep diagM ps pv convStep
  have rank := LCRank_of_threshold scalar large sp
  have entry := LCEntry_of_walk bound walk norm rank entryB
  exact ⟨bare zero rangeF convF, LCOneStep_of_formula formula convF scaleF pull moveF radii,
    walk, rank, entry, weights sp norm weightB, LCChain_of_entry sp splitF reflF norm entry⟩

end Parisi
