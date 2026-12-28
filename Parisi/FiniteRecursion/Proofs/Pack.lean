module
public import Parisi.FiniteRecursion.Statements.Rows

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory ProbabilityTheory Parisi.Cascade

private def joinFun (α β : Type) [Fintype α] [Fintype β] :
    ℝ × ((α → ℝ) × (β → ℝ)) → Option (α ⊕ β) → ℝ :=
  ⇑(MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm ∘ Prod.swap ∘
    Prod.map id ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm

private theorem joinFun_measurable (α β : Type) [Fintype α] [Fintype β] :
    Measurable (joinFun α β) := by
  unfold joinFun
  have h1 : Measurable ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm.measurable
  have h2 : Measurable ⇑(MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm :=
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm.measurable
  exact h2.comp (measurable_swap.comp (measurable_id.prodMap h1))

private theorem iid_eq_pi (T : Type) [Fintype T] :
    (Parisi.iid T).toMeasure = Measure.pi fun _ : T => gaussianReal 0 1 := by
  unfold Parisi.iid
  change Measure.infinitePi (fun _ : T => gaussianReal 0 1) = _
  exact Measure.infinitePi_eq_pi (fun _ : T => gaussianReal 0 1)

private theorem join_map (α β : Type) [Fintype α] [Fintype β] :
    Measure.map (joinFun α β)
      ((gaussianReal 0 1).prod ((Measure.pi fun _ : α => gaussianReal 0 1).prod
        (Measure.pi fun _ : β => gaussianReal 0 1))) =
      Measure.pi fun _ : Option (α ⊕ β) => gaussianReal 0 1 := by
  have hS : Measurable ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm.measurable
  have hPO : Measurable ⇑(MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm :=
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm.measurable
  have hFm : Measurable (Prod.map (id : ℝ → ℝ)
      ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm) :=
    (measurable_id : Measurable (id : ℝ → ℝ)).prodMap hS
  have hSpi : Measure.map ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm
      ((Measure.pi fun _ : α => gaussianReal 0 1).prod
        (Measure.pi fun _ : β => gaussianReal 0 1)) =
      Measure.pi fun _ : α ⊕ β => gaussianReal 0 1 :=
    (measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : α ⊕ β => ℝ) (fun _ => gaussianReal 0 1)).map_eq
  have hC : Measure.map (Prod.map id ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm)
      ((gaussianReal 0 1).prod ((Measure.pi fun _ : α => gaussianReal 0 1).prod
        (Measure.pi fun _ : β => gaussianReal 0 1))) =
      (gaussianReal 0 1).prod (Measure.pi fun _ : α ⊕ β => gaussianReal 0 1) := by
    rw [← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id, hSpi]
  have hSw : Measure.map Prod.swap ((gaussianReal 0 1).prod
      (Measure.pi fun _ : α ⊕ β => gaussianReal 0 1)) =
      (Measure.pi fun _ : α ⊕ β => gaussianReal 0 1).prod (gaussianReal 0 1) :=
    Measure.prod_swap
  have e1 : Measure.map ⇑(MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm
      (Measure.map Prod.swap (Measure.map
        (Prod.map id ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm)
        ((gaussianReal 0 1).prod ((Measure.pi fun _ : α => gaussianReal 0 1).prod
          (Measure.pi fun _ : β => gaussianReal 0 1))))) =
      Measure.map (joinFun α β)
        ((gaussianReal 0 1).prod ((Measure.pi fun _ : α => gaussianReal 0 1).prod
          (Measure.pi fun _ : β => gaussianReal 0 1))) := by
    rw [Measure.map_map hPO measurable_swap, Measure.map_map (hPO.comp measurable_swap) hFm]
    all_goals rfl
  calc Measure.map (joinFun α β)
        ((gaussianReal 0 1).prod ((Measure.pi fun _ : α => gaussianReal 0 1).prod
          (Measure.pi fun _ : β => gaussianReal 0 1)))
      = Measure.map ⇑(MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm
          (Measure.map Prod.swap (Measure.map
            (Prod.map id ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => ℝ)).symm)
            ((gaussianReal 0 1).prod ((Measure.pi fun _ : α => gaussianReal 0 1).prod
              (Measure.pi fun _ : β => gaussianReal 0 1))))) := e1.symm
    _ = Measure.map ⇑(MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm
          (Measure.map Prod.swap ((gaussianReal 0 1).prod
            (Measure.pi fun _ : α ⊕ β => gaussianReal 0 1))) := by
        rw [hC]
    _ = Measure.map ⇑(MeasurableEquiv.piOptionEquivProd (fun _ : Option (α ⊕ β) => ℝ)).symm
          ((Measure.pi fun _ : α ⊕ β => gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        rw [hSw]
    _ = Measure.pi fun _ : Option (α ⊕ β) => gaussianReal 0 1 :=
        Measure.pi_map_piOptionEquivProd (fun _ => gaussianReal 0 1)

public theorem Pack : Parisi.FiniteRecursion.PackStatement := by
  intro hpick r n a
  obtain ⟨hpm, hpl⟩ := hpick r n a
  have hT : Measurable (fun v : ℝ × Marks r ℝ × (Fin n → ℝ) => (v.1, (pick a v.2.1, v.2.2))) :=
    measurable_fst.prodMk ((hpm.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hpack : Parisi.FiniteRecursion.pack a = joinFun (Used a) (Fin n) ∘
      (fun v : ℝ × Marks r ℝ × (Fin n → ℝ) => (v.1, (pick a v.2.1, v.2.2))) := by
    funext v c
    rcases c with _ | (u | j) <;> rfl
  have hG : (gaussianInputs r n).toMeasure = (gaussianReal 0 1).prod
      ((markLaw (normals r)).toMeasure.prod (Parisi.iid (Fin n)).toMeasure) := rfl
  have hsplit : Measure.map (fun v : ℝ × Marks r ℝ × (Fin n → ℝ) => (v.1, (pick a v.2.1, v.2.2)))
      ((gaussianReal 0 1).prod ((markLaw (normals r)).toMeasure.prod
        (Parisi.iid (Fin n)).toMeasure)) =
      (gaussianReal 0 1).prod (((markLaw (normals r)).toMeasure.map (pick a)).prod
        (Parisi.iid (Fin n)).toMeasure) := by
    show Measure.map (Prod.map id (Prod.map (pick a) id)) _ = _
    rw [← Measure.map_prod_map _ _ measurable_id (hpm.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hpm measurable_id, Measure.map_id, Measure.map_id]
  constructor
  · rw [hpack]
    exact (joinFun_measurable (Used a) (Fin n)).comp hT
  · rw [hG, hpack, ← Measure.map_map (joinFun_measurable (Used a) (Fin n)) hT, hsplit, hpl,
      iid_eq_pi (Used a), iid_eq_pi (Fin n), iid_eq_pi (Columns a)]
    exact join_map (Used a) (Fin n)

end Parisi.FiniteRecursion.Proofs
