-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK042

open MeasureTheory ProbabilityTheory Set
open SpinGlass SpinGlass.BP SpinGlass.BP.GK

noncomputable section

def idxFin (L : List ℝ) (t : ℝ) (h : t ∈ L) : Fin L.length :=
  ⟨L.idxOf t, List.idxOf_lt_length_iff.mpr h⟩

theorem getElem_idxFin (L : List ℝ) (t : ℝ) (h : t ∈ L) : L[idxFin L t h] = t :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)

theorem idxFin_val (L : List ℝ) (t : ℝ) (h : t ∈ L) : (idxFin L t h : ℕ) = L.idxOf t := rfl

theorem nodup_of_pairwise_lt {L : List ℝ} (h : L.Pairwise (· < ·)) : L.Nodup :=
  h.imp fun hlt ↦ hlt.ne

theorem idxFin_eq_of_getElem {L : List ℝ} (hL : L.Nodup) (i : Fin L.length) (t : ℝ)
    (h : t ∈ L) (hi : L[i] = t) : idxFin L t h = i := by
  apply Fin.ext
  rw [idxFin_val, ← hi]
  exact hL.idxOf_getElem i.val i.isLt

theorem fin_eq_of_getElem_eq {L : List ℝ} (hL : L.Nodup) (i j : Fin L.length)
    (h : L[i] = L[j]) : i = j := by
  apply Fin.ext
  exact (hL.idxOf_getElem i.val i.isLt).symm.trans
    ((congrArg (fun x => L.idxOf x) h).trans (hL.idxOf_getElem j.val j.isLt))

theorem not_mem_between {pre tail : List ℝ} {l m u q : ℝ}
    (hs : (pre ++ l :: m :: u :: tail).Pairwise (· < ·))
    (hq : q ∈ pre ++ l :: u :: tail) (hlq : l < q) (hqm : q ≤ m) : False := by
  obtain ⟨_, hmid, hcross⟩ := List.pairwise_append.mp hs
  obtain ⟨_, hmid'⟩ := List.pairwise_cons.mp hmid
  obtain ⟨hm, hmid''⟩ := List.pairwise_cons.mp hmid'
  obtain ⟨_, htail⟩ := List.pairwise_cons.mp hmid''
  have hmu : m < u := hm u (by simp)
  rcases List.mem_append.mp hq with h | h
  · have := hcross q h l (by simp)
    linarith
  · rcases List.mem_cons.mp h with h | h
    · linarith
    rcases List.mem_cons.mp h with h | h
    · linarith
    · have := (List.pairwise_cons.mp hmid'').1 q h
      linarith

theorem measurable_comp_index {V : Type} {n m : ℕ} (e : Fin n → Fin m) :
    Measurable (fun ys : Fin m → V → ℝ ↦ ys ∘ e) :=
  measurable_pi_iff.mpr (fun k ↦ measurable_pi_apply (e k))

theorem refine_mean_eq {V : Type} [Fintype V] (c : ℝ) (ν : OrderParameter)
    (old new : List ℝ) (hold : old.Pairwise (· < ·)) (hnew : new.Pairwise (· < ·))
    (hhead : old.head? = new.head?) (hlast : old.getLast? = new.getLast?)
    (hsub : ∀ x ∈ old, x ∈ new)
    (hOrd : OrderedRefinementInduction)
    (hCDF : ∀ l m : ℝ, l ≤ m → (∀ q ∈ old, q ∉ Ioc l m) → cumulative ν m = cumulative ν l)
    (hStep : ∀ (pre tail : List ℝ) (l m u : ℝ), cumulative ν m = cumulative ν l →
      (pre ++ l :: m :: u :: tail).Pairwise (· < ·) →
      ∀ (e : Fin (pre ++ l :: u :: tail).length → Fin (pre ++ l :: m :: u :: tail).length),
        (∀ j, (pre ++ l :: m :: u :: tail)[e j] = (pre ++ l :: u :: tail)[j]) →
      ∀ (f : (Fin (pre ++ l :: u :: tail).length → V → ℝ) × Config V → ℝ), Measurable f →
        (∃ C : ℝ, ∀ y, |f y| ≤ C) → ∀ (b : Bond V → ℝ) (x : V → ℝ),
        recordedPathMean b c ν (pre ++ l :: m :: u :: tail) (fun ys σ ↦ f (ys ∘ e, σ)) x =
          recordedPathMean b c ν (pre ++ l :: u :: tail) (fun ys σ ↦ f (ys, σ)) x) :
    ∀ (e : Fin old.length → Fin new.length), (∀ k, new[e k] = old[k]) →
      ∀ (f : (Fin old.length → V → ℝ) × Config V → ℝ), Measurable f →
      (∃ C : ℝ, ∀ y, |f y| ≤ C) → ∀ (b : Bond V → ℝ) (x : V → ℝ),
      recordedPathMean b c ν new (fun ys σ ↦ f (ys ∘ e, σ)) x =
        recordedPathMean b c ν old (fun ys σ ↦ f (ys, σ)) x := by
  refine hOrd old new hold hnew hhead hlast hsub
    (fun L ↦ ∀ (e : Fin old.length → Fin L.length), (∀ k, L[e k] = old[k]) →
      ∀ (f : (Fin old.length → V → ℝ) × Config V → ℝ), Measurable f →
      (∃ C : ℝ, ∀ y, |f y| ≤ C) → ∀ (b : Bond V → ℝ) (x : V → ℝ),
      recordedPathMean b c ν L (fun ys σ ↦ f (ys ∘ e, σ)) x =
        recordedPathMean b c ν old (fun ys σ ↦ f (ys, σ)) x) ?_ ?_
  ·
    intro e he f _ _ b x
    have he' : ∀ k, e k = k := fun k ↦ fin_eq_of_getElem_eq (nodup_of_pairwise_lt hold) _ _ (he k)
    have hfun : (fun ys σ ↦ f (ys ∘ e, σ)) = (fun ys σ ↦ f (ys, σ)) := by
      funext ys σ
      congr 2
      funext k
      simp [he']
    rw [hfun]
  ·
    intro pre tail l m u hs hsubold hcur e' he' f hf hb b x
    have hlm : l < m := (List.pairwise_cons.mp (List.pairwise_append.mp hs |>.2.1)).1 m (by simp)
    have hcum : cumulative ν m = cumulative ν l := by
      refine hCDF l m hlm.le fun q hq hqI ↦ ?_
      exact not_mem_between hs (hsubold q hq) hqI.1 hqI.2
    have hnodup : (pre ++ l :: m :: u :: tail).Nodup := nodup_of_pairwise_lt hs
    have hmem_cur : ∀ y ∈ pre ++ l :: u :: tail, y ∈ pre ++ l :: m :: u :: tail := by
      intro y hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      tauto
    have hmemO : ∀ k : Fin old.length, old[k] ∈ pre ++ l :: u :: tail := fun k ↦
      hsubold _ (List.getElem_mem k.isLt)
    let e : Fin old.length → Fin (pre ++ l :: u :: tail).length :=
      fun k ↦ idxFin _ old[k] (hmemO k)
    let e2 : Fin (pre ++ l :: u :: tail).length → Fin (pre ++ l :: m :: u :: tail).length :=
      fun j ↦ idxFin _ (pre ++ l :: u :: tail)[j] (hmem_cur _ (List.getElem_mem j.isLt))
    have he_cur : ∀ k, (pre ++ l :: u :: tail)[e k] = old[k] := fun k ↦ getElem_idxFin _ _ _
    have he2 : ∀ j, (pre ++ l :: m :: u :: tail)[e2 j] = (pre ++ l :: u :: tail)[j] :=
      fun j ↦ getElem_idxFin _ _ _
    have hcomp : ∀ k, e2 (e k) = e' k := by
      intro k
      exact idxFin_eq_of_getElem hnodup (e' k) _ _ ((he' k).trans (he_cur k).symm)
    have hgm : Measurable (fun y : (Fin (pre ++ l :: u :: tail).length → V → ℝ) × Config V ↦
        f (y.1 ∘ e, y.2)) :=
      hf.comp (((measurable_comp_index e).comp measurable_fst).prodMk measurable_snd)
    have hgb : ∃ C : ℝ, ∀ y : (Fin (pre ++ l :: u :: tail).length → V → ℝ) × Config V,
        |f (y.1 ∘ e, y.2)| ≤ C := by
      obtain ⟨C, hC⟩ := hb
      exact ⟨C, fun y ↦ hC _⟩
    have hkey := hStep pre tail l m u hcum hs e2 he2 _ hgm hgb b x
    have hL : (fun ys σ ↦ f ((ys ∘ e2) ∘ e, σ)) = (fun ys σ ↦ f (ys ∘ e', σ)) := by
      funext ys σ
      congr 2
      funext k
      show ys (e2 (e k)) = ys (e' k)
      rw [hcomp k]
    have hkey' : recordedPathMean b c ν (pre ++ l :: m :: u :: tail)
        (fun ys σ ↦ f (ys ∘ e', σ)) x =
        recordedPathMean b c ν (pre ++ l :: u :: tail) (fun ys σ ↦ f (ys ∘ e, σ)) x := by
      rw [← hL]
      exact hkey
    refine hkey'.trans ?_
    exact hcur e he_cur f hf hb b x

theorem measurable_rawField {V : Type} [Fintype V] (q : GRID0.Trial V) (t : ℝ) :
    Measurable (fun z : q.Noise → ℝ ↦ q.rawField z t) := by
  unfold GRID0.Trial.rawField
  refine measurable_pi_iff.mpr (fun i ↦ ?_)
  refine Finset.measurable_sum _ (fun j _ ↦ ?_)
  split_ifs <;> fun_prop

theorem measurable_rawBonds {V : Type} [Fintype V] (q : GRID0.Trial V) :
    Measurable (fun z : q.Noise → ℝ ↦ q.rawBonds z) := by
  unfold GRID0.Trial.rawBonds
  exact measurable_pi_iff.mpr (fun e ↦ measurable_const.mul (measurable_pi_apply _))

theorem observation_integral {V : Type} [Fintype V] (q : GRID0.Trial V) (times : List ℝ)
    (ι : Fin times.length → Fin q.levels.length) (hι : ∀ j, q.levels[ι j] = times[j])
    (hPL : PathLawIntegrals q)
    (f : (Bond V → ℝ) × (Fin times.length → V → ℝ) × Config V → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(q.observationLaw times) =
      ∫ disorder, recordedPathMean (fun e ↦ disorder (.inl e)) q.variances.2.1 q.law q.levels
        (fun ys σ ↦ f ((fun e ↦ disorder (.inl e)), (fun j ↦ ys (ι j)), σ)) (fieldValue disorder)
        ∂gridDisorderLaw q.variances.1 q.variances.2.2 := by
  have hφ : Measurable (fun zσ : (q.Noise → ℝ) × Config V ↦
      (q.rawBonds zσ.1, fun j : Fin times.length ↦ q.rawField zσ.1 times[j], zσ.2)) :=
    ((measurable_rawBonds q).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr (fun j : Fin times.length ↦
        (measurable_rawField q times[j]).comp measurable_fst)).prodMk
        measurable_snd)
  have hF : Measurable (fun y : (Bond V → ℝ) × (Fin q.levels.length → V → ℝ) × Config V ↦
      f (y.1, (fun j : Fin times.length ↦ y.2.1 (ι j)), y.2.2)) :=
    hf.comp (measurable_fst.prodMk (((measurable_comp_index (V := V) ι).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  have key := (hPL (fun y ↦ f (y.1, (fun j ↦ y.2.1 (ι j)), y.2.2)) hF ⟨C, fun y ↦ hC _⟩).2
  rw [GRID0.Trial.observationLaw, integral_map_of_stronglyMeasurable hφ hf.stronglyMeasurable,
    ← key]
  congr 1
  funext zσ
  have hfields : (fun j : Fin times.length ↦ q.rawField zσ.1 (q.levels[ι j])) =
      (fun j : Fin times.length ↦ q.rawField zσ.1 times[j]) :=
    funext fun j ↦ by rw [hι j]
  show f (q.rawBonds zσ.1, (fun j : Fin times.length ↦ q.rawField zσ.1 times[j]), zσ.2) =
    f (q.rawBonds zσ.1, (fun j : Fin times.length ↦ q.rawField zσ.1 (q.levels[ι j])), zσ.2)
  rw [hfields]

theorem observation_finite {V : Type} [Fintype V] (q : GRID0.Trial V) (times : List ℝ)
    (hPL : PathLawIntegrals q) : IsFiniteMeasure (q.observationLaw times) := by
  have hI := (hPL (fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by simp⟩).1
  have hfin : IsFiniteMeasure q.pathLaw := by
    rcases (integrable_const_iff (μ := q.pathLaw)).mp hI with h | h
    · norm_num at h
    · exact h
  unfold GRID0.Trial.observationLaw
  infer_instance

theorem main : SpinGlass.BP.GK.ObservationRefinement := by
  intro hOrd hCDF hIns hBounds V _ p hp hEq hFeas hPath levels hLevels hSub times hTimes
  have hgrid : IsTrialGrid p.law p.levels := hp.2.2
  have hPL0 : PathLawIntegrals p := hPath p.levels hgrid
  have hPL1 : PathLawIntegrals ({ p with levels := levels } : GRID0.Trial V) :=
    hPath levels hLevels
  have hStep := hIns hBounds V p.variances.2.1 p.law hEq hFeas
  have hMean := refine_mean_eq (V := V) p.variances.2.1 p.law p.levels levels
    hgrid.2.2.1 hLevels.2.2.1 (by rw [hgrid.1, hLevels.1]) (by rw [hgrid.2.1, hLevels.2.1])
    hSub hOrd (fun l m h1 h2 ↦ hCDF p.law p.levels hgrid l m h1 h2) hStep
  have hobs : ∀ f : (Bond V → ℝ) × (Fin times.length → V → ℝ) × Config V → ℝ,
      Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      ∫ y, f y ∂(({ p with levels := levels } : GRID0.Trial V).observationLaw times) =
        ∫ y, f y ∂(p.observationLaw times) := by
    intro f hf hfb
    obtain ⟨C, hC⟩ := hfb
    let ι : Fin times.length → Fin p.levels.length :=
      fun j ↦ idxFin p.levels times[j] (hTimes _ (List.getElem_mem j.isLt))
    have hι : ∀ j, p.levels[ι j] = times[j] := fun j ↦ getElem_idxFin _ _ _
    let ι' : Fin times.length → Fin levels.length :=
      fun j ↦ idxFin levels times[j] (hSub _ (hTimes _ (List.getElem_mem j.isLt)))
    have hι' : ∀ j, levels[ι' j] = times[j] := fun j ↦ getElem_idxFin _ _ _
    let e : Fin p.levels.length → Fin levels.length :=
      fun k ↦ idxFin levels p.levels[k] (hSub _ (List.getElem_mem k.isLt))
    have he : ∀ k, levels[e k] = p.levels[k] := fun k ↦ getElem_idxFin _ _ _
    have heι : ∀ j, e (ι j) = ι' j := by
      intro j
      apply Fin.ext
      show levels.idxOf p.levels[ι j] = levels.idxOf times[j]
      rw [hι j]
    rw [observation_integral _ times ι' hι' hPL1 f hf C hC,
      observation_integral _ times ι hι hPL0 f hf C hC]
    congr 1
    funext disorder
    let g : (Fin p.levels.length → V → ℝ) × Config V → ℝ := fun y ↦
      f ((fun e ↦ disorder (.inl e)), (fun j ↦ y.1 (ι j)), y.2)
    have hgm : Measurable g :=
      hf.comp ((measurable_const.prodMk (((measurable_comp_index (V := V) ι).comp
        measurable_fst).prodMk measurable_snd)))
    have hgb : ∃ C' : ℝ, ∀ y, |g y| ≤ C' := ⟨C, fun y ↦ hC _⟩
    have h := hMean e he g hgm hgb (fun e ↦ disorder (.inl e)) (fieldValue disorder)
    have hfun : (fun (ys : Fin levels.length → V → ℝ) σ ↦
        f ((fun e ↦ disorder (.inl e)), (fun j ↦ ys (ι' j)), σ)) =
        (fun ys σ ↦ g (ys ∘ e, σ)) := by
      funext ys σ
      simp only [g, Function.comp, heι]
    rw [hfun]
    exact h
  have := observation_finite ({ p with levels := levels } : GRID0.Trial V) times hPL1
  have := observation_finite p times hPL0
  apply Measure.ext
  intro A hA
  have h := hobs (A.indicator (1 : (Bond V → ℝ) × (Fin times.length → V → ℝ) × Config V → ℝ))
    (measurable_const.indicator hA) ⟨1, fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]⟩
  rw [integral_indicator_one hA, integral_indicator_one hA] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ A) (measure_ne_top _ A)).mp h

end

end SpinGlass.W.GK042
