module
public import Parisi.Profile.Statements.Kernels

public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local Contracts Cascade

theorem profileBindMap : profileBindMapStatement := by
  intro A B X _ _ _ μ f k hf hk
  rw [Measure.bind, Measure.bind, Measure.map_map hk hf]
  rfl

theorem profileSwitchOrder_of_bind (prod : profileBindProdStatement)
    (swap : profileBindSwapStatement) : profileSwitchOrderStatement := by
  intro A S B Y _ _ _ _ μ ρ _ _ κ F L R prob hk hF hL hR left right
  rw [Measure.bind_bind hk.aemeasurable hL.aemeasurable, prod A B Y μ ρ R hR]
  apply congrArg (Measure.bind μ)
  funext a
  let := prob a
  rw [funext left, funext (right a)]
  exact swap S B Y (κ a) ρ F hF

theorem profileLeading_of_replicas (rep : ReplicasStatement) : profileLeadingStatement :=
  fun X _ G n => (rep.1 X).2 G n Fin.val Fin.val_injective

theorem profilePiMeas_of_leading (rep : profileReplicaMeasStatement)
    (leading : profileLeadingStatement) : profilePiMeasStatement := by
  intro n
  have hm : Measurable (fun σ : ℕ → ℝ => fun b : Fin n => σ b.val) := by fun_prop
  simp_rw [← leading ℝ _ n]
  exact (Measure.measurable_map _ hm).comp (measurable_subtype_coe.comp (rep ℝ))

theorem profileNuMeas_of_image (spin : SpinKernelStatement)
    (cont : profileIncidentContinuousStatement) (img : profileFiniteImageStatement) :
    profileNuMeasStatement := by
  intro p V _ _ K i
  have hd : Measurable (deleteSite p K i).realized :=
    (spin.2.2.1 _ p (cavityProfile K i)).1
  exact img (ProfileEnv i) (Spin (Outside i)) (fun e => (deleteSite p K i).realized e.1)
    (fun e => incident p K i e.2) (hd.comp measurable_fst)
    (fun τ => (cont p V K i).measurable.comp (measurable_snd.prodMk measurable_const))

theorem profileCavityRep_of_bind (spin : SpinKernelStatement)
    (rep : profileReplicaMeasStatement) (bindMap : profileBindMapStatement) :
    profileCavityRepStatement := by
  intro p V _ _ K i
  have hd := (spin.2.2.1 _ p (cavityProfile K i)).1
  have hk : Measurable (fun G : Law (Spin (Outside i)) => (replicas G).toMeasure) :=
    measurable_subtype_coe.comp (rep _)
  exact ⟨hk.comp hd, bindMap _ _ _ (iid (Features (Outside i))).toMeasure _ _ hd hk⟩

theorem profileBlockMeas_of_incident (cont : profileIncidentContinuousStatement) :
    profileBlockMeasStatement := by
  intro p V _ _ K i n
  apply measurable_pi_iff.mpr
  intro b
  exact (cont p V K i).measurable.comp
    (measurable_snd.prodMk ((measurable_pi_apply b.val).comp measurable_fst))

theorem profileIidBlock_of_image (cont : profileIncidentContinuousStatement)
    (leading : profileLeadingStatement) (img : profileReplicaImageStatement) :
    profileIidBlockStatement := by
  intro p V _ _ K i n a g
  have hm : Measurable (incident p K i g) :=
    (cont p V K i).measurable.comp (measurable_const.prodMk measurable_id)
  exact img _ ((deleteSite p K i).realized a) n _ hm (leading _ _ n)

end Parisi
