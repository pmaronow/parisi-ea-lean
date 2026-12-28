module
public import Parisi.Profile.Statements.Blocks

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts Cascade

theorem profileIncidentLin : profileIncidentLinStatement := by
  intro p V _ _ K i g τ
  exact Finset.sum_congr rfl (fun j _ => mul_right_comm _ _ _)

theorem profileNormalBlock_of_gram (normal : NormalRealizationStatement)
    (outside : profileOutsideSumStatement) (entry : profileArrayEntriesStatement)
    (linear : profileIncidentLinStatement) (gram : profileCoeffGramStatement) :
    profileNormalBlockStatement := by
  intro p V _ _ K i C hK hC n σ
  let w := fun j : Outside i => K i j.val
  let A := Matrix.of fun a b : Fin n => p.t * (profileArray C w σ a.val b.val).val
  let B := fun a : Fin n => profileCoeff p K i (σ a.val)
  have he := entry (Outside i) C w (fun j => hK.2.1 i j.val)
    ((outside V K i hK).trans_le hC) σ
  have hcov : ∀ a b, (∑ j, B a j * B b j) = A a b := by
    intro a b
    exact (gram p V K i hK σ a.val b.val).trans
      (congrArg (p.t * ·) (he a.val b.val).2.1.symm)
  have hn := ((normal (Fin n)).2 (Outside i) A B hcov).2
  refine hn.symm.trans ?_
  apply congrArg (fun f => (iid (Outside i)).toMeasure.map f)
  funext g b
  exact (linear p V K i g (σ b.val)).symm

theorem profileLeftBind_of_array (mapped : profileArrayMapStatement)
    (cont : profileArrayContinuousStatement) (rep : profileCavityRepStatement)
    (bindMap : profileBindMapStatement) (normal : profileNormalMeasStatement) :
    profileLeftBindStatement := by
  intro p V _ _ K i C n
  let w := fun j : Outside i => K i j.val
  unfold minusLaw
  rw [mapped _ C _ w, (rep p V K i).2]
  exact bindMap _ _ _ _ _ _ (cont _ C w).measurable (normal p C n)

theorem profileGaussianBlocks_of_switch (switch : profileSwitchOrderStatement)
    (bindMap : profileBindMapStatement) (left : profileLeftBindStatement)
    (rep : profileCavityRepStatement) (cont : profileArrayContinuousStatement)
    (normalMeas : profileNormalMeasStatement) (nu : profileNuMeasStatement)
    (piMeas : profilePiMeasStatement) (block : profileBlockMeasStatement)
    (gauss : profileNormalBlockStatement) (indep : profileIidBlockStatement) :
    profileGaussianBlocksStatement := by
  intro p V _ _ K i C hK hC n _
  let w := fun j : Outside i => K i j.val
  let D := fun ν : Law ℝ => Measure.pi fun _ : Fin n => ν.toMeasure
  have h := switch _ _ _ _ (iid (Features (Outside i))).toMeasure (iid (Outside i)).toMeasure
    (profileCavityRep p K i) (profileReplicaBlock p K i n)
    (fun σ => profileNormalKernel p C n (profileArray C w σ))
    (fun e => D (profileNu p K i e)) (fun a => by unfold profileCavityRep; infer_instance)
    (rep p V K i).1 (block p V K i n) ((normalMeas p C n).comp (cont _ C w).measurable)
    ((piMeas n).comp (nu p V K i)) (gauss p V K i C hK hC n) (indep p V K i n)
  exact (left p V K i C n).trans (h.trans
    (bindMap _ _ _ (profileEnvMeasure i) (profileNu p K i) D (nu p V K i) (piMeas n)).symm)

theorem profileEvaluation_of_blocks (eval : CavityEvaluationStatement)
    (site : profileSiteLawsStatement) (blocks : profileGaussianBlocksStatement)
    (nu : profileNuMeasStatement) (image : profileCoshImageStatement)
    (transfer : profileMixLogStatement) : profileEvaluationStatement := by
  intro p V _ _ K i C hK hC h
  have hg := (site p V K i C hK hC).2.1
  have he := eval.2 p C.val C.property _ _ hg (blocks p V K i C hK hC) h
  have ht := transfer p V K i h (nu p V K i) (fun e => (image p V K i h e).2) he.2.1
  have eq := ht.2.symm.trans he.2.2.symm
  have lb := (((eval.1 p C.val C.property).2 _ hg).2.2.1 h).1
  exact ⟨eq, lb.trans_eq eq.symm, ht.1⟩

end Parisi
