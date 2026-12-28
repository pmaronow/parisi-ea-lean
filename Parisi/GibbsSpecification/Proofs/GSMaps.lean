module
public import Parisi.GibbsSpecification.Statements.Coordinates

namespace Parisi.GibbsSpecification.Proofs

private theorem bondValue_eq_proj {α : Type} (c : Sym2 α) (h : ¬c.IsDiag) :
    (fun w : SpinGlass.Disorder α => SpinGlass.bondValue w c) =
      fun w => w (Sum.inl ⟨c, h⟩) := by
  funext w
  simp only [SpinGlass.bondValue, dite_eq_left h]

private theorem bondValue_eq_zero {α : Type} (c : Sym2 α) (h : c.IsDiag) :
    (fun w : SpinGlass.Disorder α => SpinGlass.bondValue w c) = fun _ => 0 := by
  funext w
  unfold SpinGlass.bondValue
  rw [dite_eq_right (not_not.mpr h)]

private theorem bondValue_continuous {α : Type} (c : Sym2 α) :
    Continuous fun w : SpinGlass.Disorder α => SpinGlass.bondValue w c := by
  by_cases h : ¬c.IsDiag
  · rw [bondValue_eq_proj c h]
    exact continuous_apply _
  · rw [bondValue_eq_zero c (not_not.mp h)]
    exact continuous_const

private theorem bondValue_measurable {α : Type} (c : Sym2 α) :
    Measurable fun w : SpinGlass.Disorder α => SpinGlass.bondValue w c := by
  by_cases h : ¬c.IsDiag
  · rw [bondValue_eq_proj c h]
    exact measurable_pi_apply _
  · rw [bondValue_eq_zero c (not_not.mp h)]
    exact measurable_const

private theorem gsRead_continuous {d : Dim} {V : Type} [AddCommGroup V] (p : Parameters)
    (e : Axis d → V) : Continuous (gsRead p e) := by
  refine continuous_pi fun x => continuous_pi fun j => ?_
  cases j with
  | none =>
    show Continuous fun w : SpinGlass.Disorder V => w (Sum.inr x)
    exact continuous_apply _
  | some i =>
    show Continuous fun w : SpinGlass.Disorder V =>
      SpinGlass.bondValue w (gsPair e (x, i)) / coupling p d
    exact (bondValue_continuous _).div_const _

private theorem gsRead_measurable {d : Dim} {V : Type} [AddCommGroup V] (p : Parameters)
    (e : Axis d → V) : Measurable (gsRead p e) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun j => ?_
  cases j with
  | none =>
    show Measurable fun w : SpinGlass.Disorder V => w (Sum.inr x)
    exact measurable_pi_apply _
  | some i =>
    show Measurable fun w : SpinGlass.Disorder V =>
      SpinGlass.bondValue w (gsPair e (x, i)) / coupling p d
    exact (bondValue_measurable _).div_const _

private theorem gsPad_bond_measurable {d : Dim} {V : Type} [AddCommGroup V] (p : Parameters)
    (e : Axis d → V) (hinj : Function.Injective (gsPair e)) (c : Sym2 V) :
    Measurable fun ω : Disorder d V =>
      Function.extend (gsPair e) (fun a => coupling p d * ω a.1 (some a.2)) (fun _ => 0) c := by
  by_cases h : ∃ a, gsPair e a = c
  · obtain ⟨a, rfl⟩ := h
    have hf : (fun ω : Disorder d V =>
        Function.extend (gsPair e) (fun a => coupling p d * ω a.1 (some a.2)) (fun _ => 0)
          (gsPair e a)) =
        fun ω => coupling p d * ω a.1 (some a.2) :=
      funext fun ω => hinj.extend_apply _ _ _
    rw [hf]
    exact measurable_const.mul
      ((measurable_pi_apply (some a.2)).comp (measurable_pi_apply a.1))
  · have hf : (fun ω : Disorder d V =>
        Function.extend (gsPair e) (fun a => coupling p d * ω a.1 (some a.2)) (fun _ => 0) c) =
        fun _ => 0 :=
      funext fun ω => Function.extend_apply' _ _ _ h
    rw [hf]
    exact measurable_const

private theorem gsPad_measurable {d : Dim} {V : Type} [AddCommGroup V] (p : Parameters)
    (e : Axis d → V) (hinj : Function.Injective (gsPair e)) : Measurable (gsPad p e) := by
  refine measurable_pi_iff.2 fun s => ?_
  cases s with
  | inl b =>
    show Measurable fun ω : Disorder d V =>
      Function.extend (gsPair e) (fun a => coupling p d * ω a.1 (some a.2)) (fun _ => 0) b.val
    exact gsPad_bond_measurable p e hinj b.val
  | inr x =>
    show Measurable fun ω : Disorder d V => ω x none
    exact (measurable_pi_apply none).comp (measurable_pi_apply x)

public theorem GSMaps : Parisi.GSMapsStatement := by
  intro p d V inst e hdir
  have hinj : Function.Injective (gsPair e) := hdir.2.2
  exact ⟨gsRead_continuous p e, gsRead_measurable p e, gsPad_measurable p e hinj⟩

end Parisi.GibbsSpecification.Proofs
