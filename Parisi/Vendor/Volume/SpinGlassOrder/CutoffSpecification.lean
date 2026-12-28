-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Specification
public import Parisi.Vendor.Volume.SpinGlassOrder.SpectralWindows
public import Mathlib.Data.Finset.Sym

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory Set
open scoped BigOperators Classical Topology

noncomputable section

def bondRadius {V : Type} [Sub V] (radius : V → ℕ) (e : Bond V) : ℕ :=
  radius (e.val.out.2 - e.val.out.1)

theorem bondRadius_eq {V : Type} [AddCommGroup V]
    (radius : V → ℕ) (hEven : ∀ z, radius (-z) = radius z)
    {e : Bond V} {x y : V} (h : e.val = Sym2.mk x y) :
    bondRadius radius e = radius (y - x) := by
  have hOrientation : e.val.out.1 = x ∧ e.val.out.2 = y ∨
      e.val.out.1 = y ∧ e.val.out.2 = x :=
    Sym2.eq_iff.mp ((Quot.out_eq e.val).trans h)
  rcases hOrientation with hxy | hyx
  · simp only [bondRadius, hxy.1, hxy.2]
  · rw [bondRadius, hyx.1, hyx.2, ← neg_sub y x, hEven]

theorem latticeRadius_neg {d : ℕ} (z : Lattice d) :
    latticeRadius (-z) = latticeRadius z := by
  simp [latticeRadius]

theorem residueSize_neg {d n : ℕ} (z : Torus d n) :
    residueSize (-z) = residueSize z := by
  simp [residueSize, ZMod.natAbs_valMinAbs_neg]

def cutoffDisorder {V : Type} [Sub V] (radius : V → ℕ) (R : ℕ) (ω : Disorder V) : Disorder V :=
  fun
  | .inl e => if bondRadius radius e ≤ R then ω (.inl e) else 0
  | .inr x => ω (.inr x)

def latticeCutoffSites {d : ℕ} (Λ : Finset (Lattice d)) (R : ℕ) : Finset (Lattice d) :=
  Λ ∪ Λ.biUnion (fun x => (windowCube d R).image fun z => x + z)

theorem mem_latticeCutoffSites_self {d R : ℕ} {Λ : Finset (Lattice d)} {x : Lattice d}
    (hx : x ∈ Λ) : x ∈ latticeCutoffSites Λ R :=
  Finset.mem_union_left _ hx

theorem mem_windowCube_iff_latticeRadius_le {d R : ℕ} {z : Lattice d} :
    z ∈ windowCube d R ↔ latticeRadius z ≤ R := by
  rw [mem_windowCube_iff_natAbs_le, latticeRadius, Finset.sup_le_iff]
  simp

theorem mem_latticeCutoffSites_add {d R : ℕ} {Λ : Finset (Lattice d)} {x z : Lattice d}
    (hx : x ∈ Λ) (hz : latticeRadius z ≤ R) : x + z ∈ latticeCutoffSites Λ R :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨x, hx, Finset.mem_image.mpr ⟨z, mem_windowCube_iff_latticeRadius_le.mpr hz, rfl⟩⟩)

def bondsWithin {V : Type} (S : Finset V) : Finset (Bond V) :=
  (S.sym2.filter (fun e => ¬e.IsDiag)).attach.image
    fun e => ⟨e.val, ((Finset.mem_filter (s := S.sym2) (p := fun e => ¬e.IsDiag)).mp e.2).2⟩

private theorem mem_bondsWithin {V : Type} {S : Finset V} {e : Bond V} :
    e ∈ bondsWithin S ↔ ∀ x ∈ e.val, x ∈ S := by
  unfold bondsWithin
  constructor
  · intro he
    obtain ⟨e', _, hEq⟩ := Finset.mem_image.mp he
    have hFilter := (Finset.mem_filter (s := S.sym2) (p := fun e => ¬e.IsDiag)).mp e'.2
    have hWithin := Finset.mem_sym2_iff.mp hFilter.1
    have hVal : e'.val = e.val := congrArg Subtype.val hEq
    simpa only [hVal] using hWithin
  · intro h
    have hWithin : e.val ∈ S.sym2.filter (fun e => ¬e.IsDiag) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr h, e.2⟩
    exact Finset.mem_image.mpr ⟨⟨e.val, hWithin⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

def latticeCutoffBonds {d : ℕ} (Λ : Finset (Lattice d)) (R : ℕ) : Finset (Bond (Lattice d)) :=
  (bondsWithin (latticeCutoffSites Λ R)).filter
    (fun e => (∃ x ∈ Λ, x ∈ e.val) ∧ bondRadius latticeRadius e ≤ R)

theorem mem_latticeCutoffBonds {d R : ℕ} {Λ : Finset (Lattice d)} {e : Bond (Lattice d)} :
    e ∈ latticeCutoffBonds Λ R ↔ (∃ x ∈ Λ, x ∈ e.val) ∧ bondRadius latticeRadius e ≤ R := by
  unfold latticeCutoffBonds
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨hMeet, hShort⟩
    refine Finset.mem_filter.mpr ⟨mem_bondsWithin.mpr ?_, hMeet, hShort⟩
    obtain ⟨x, hx, hxBond⟩ := hMeet
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hxBond
    have hDist : latticeRadius (z - x) ≤ R := by
      rwa [bondRadius_eq latticeRadius latticeRadius_neg hz] at hShort
    intro y hy
    rw [hz, Sym2.mem_iff] at hy
    rcases hy with hyx | hyz
    · rw [hyx]
      exact mem_latticeCutoffSites_self hx
    · rw [hyz]
      have hxz : x + (z - x) = z := by abel
      exact hxz ▸ mem_latticeCutoffSites_add hx hDist

private theorem latticeCutoffBonds_within {d R : ℕ} {Λ : Finset (Lattice d)}
    {e : Bond (Lattice d)} (he : e ∈ latticeCutoffBonds Λ R) :
    ∀ x ∈ e.val, x ∈ latticeCutoffSites Λ R := by
  unfold latticeCutoffBonds at he
  exact mem_bondsWithin.mp (Finset.mem_filter.mp he).1

theorem localExponent_latticeCutoff_eq_sum {d : ℕ} (Λ : Finset (Lattice d)) (R : ℕ)
    (ω : Disorder (Lattice d)) (σ : Config (Lattice d)) :
    localExponent Λ (cutoffDisorder latticeRadius R ω) σ =
      (∑ e ∈ latticeCutoffBonds Λ R,
        ω (.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2) +
      ∑ x ∈ Λ, fieldValue ω x * spin σ x := by
  simp only [localExponent, cutoffDisorder, fieldValue]
  congr 1
  rw [tsum_eq_sum (s := latticeCutoffBonds Λ R)]
  · apply Finset.sum_congr rfl
    intro e he
    obtain ⟨hMeet, hShort⟩ := mem_latticeCutoffBonds.mp he
    simp only [hMeet, hShort, ite_true]
  · intro e he
    by_cases hMeet : ∃ x ∈ Λ, x ∈ e.val
    · have hLong : ¬bondRadius latticeRadius e ≤ R :=
        fun hShort => he (mem_latticeCutoffBonds.mpr ⟨hMeet, hShort⟩)
      simp [hMeet, hLong]
    · simp [hMeet]

theorem localExponent_latticeCutoff_continuous {d : ℕ} (Λ : Finset (Lattice d)) (R : ℕ) :
    Continuous (fun p : Disorder (Lattice d) × Config (Lattice d) =>
      localExponent Λ (cutoffDisorder latticeRadius R p.1) p.2) := by
  have hs (x : Lattice d) : Continuous (fun p : Disorder (Lattice d) × Config (Lattice d) =>
      spin p.2 x) :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
      ((continuous_apply x).comp continuous_snd)
  have hω (i : Bond (Lattice d) ⊕ Lattice d) :
      Continuous (fun p : Disorder (Lattice d) × Config (Lattice d) => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  simp only [localExponent_latticeCutoff_eq_sum, fieldValue]
  exact (continuous_finsetSum _ fun e _ =>
    ((hω (.inl e)).mul (hs e.val.out.1)).mul (hs e.val.out.2)).add
    (continuous_finsetSum _ fun x _ => (hω (.inr x)).mul (hs x))

private theorem residue_add {d : ℕ} (n : ℕ) (x y : Lattice d) :
    residue n (x + y) = residue n x + residue n y := by
  funext i
  simp [residue]

private theorem residue_sub {d : ℕ} (n : ℕ) (x y : Lattice d) :
    residue n (x - y) = residue n x - residue n y := by
  funext i
  simp [residue]

private theorem residue_shortestRepresentative {d n : ℕ} (z : Torus d n) :
    residue n (shortestRepresentative z) = z := by
  funext i
  exact ZMod.coe_valMinAbs (z i)

private theorem residueSize_residue_of_short {d n R : ℕ} (hn : 2 * R < n + 2)
    {x : Lattice d} (hx : latticeRadius x ≤ R) : residueSize (residue n x) = latticeRadius x := by
  have hFit : fitsTorus n x := by
    intro i
    have hi : (x i).natAbs ≤ latticeRadius x :=
      Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
    omega
  change latticeRadius (shortestRepresentative (residue n x)) = latticeRadius x
  rw [shortestRepresentative_residue hFit]

def torusCutoffBonds {d n : ℕ} (Λ : Finset (Torus d n)) (R : ℕ) : Finset (Bond (Torus d n)) :=
  Finset.univ.filter (fun e => (∃ x ∈ Λ, x ∈ e.val) ∧ bondRadius residueSize e ≤ R)

theorem mem_torusCutoffBonds {d n R : ℕ} {Λ : Finset (Torus d n)} {e : Bond (Torus d n)} :
    e ∈ torusCutoffBonds Λ R ↔ (∃ x ∈ Λ, x ∈ e.val) ∧ bondRadius residueSize e ≤ R := by
  simp [torusCutoffBonds]

theorem localExponent_torusCutoff_eq_sum {d n : ℕ} (Λ : Finset (Torus d n)) (R : ℕ)
    (ω : Disorder (Torus d n)) (σ : Config (Torus d n)) :
    localExponent Λ (cutoffDisorder residueSize R ω) σ =
      (∑ e ∈ torusCutoffBonds Λ R,
        ω (.inl e) * spin σ e.val.out.1 * spin σ e.val.out.2) +
      ∑ x ∈ Λ, fieldValue ω x * spin σ x := by
  simp only [localExponent, cutoffDisorder, fieldValue, tsum_fintype]
  congr 1
  rw [torusCutoffBonds, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hMeet : ∃ x ∈ Λ, x ∈ e.val <;>
    by_cases hShort : bondRadius residueSize e ≤ R <;> simp [hMeet, hShort]

private theorem bond_ne_out {V : Type} (e : Bond V) : e.val.out.1 ≠ e.val.out.2 := by
  intro h
  apply e.2
  rw [← Quot.out_eq e.val, Sym2.mk_isDiag_iff]
  exact h

private def mapBondOn {V U : Type} (f : V → U) (S : Finset V) (hf : Set.InjOn f ↑S)
    (e : Bond V) (he : ∀ x ∈ e.val, x ∈ S) : Bond U :=
  ⟨Sym2.map f e.val, by
    have hRep : e.val = Sym2.mk e.val.out.1 e.val.out.2 := (Quot.out_eq e.val).symm
    rw [hRep, Sym2.map_mk, Sym2.mk_isDiag_iff]
    intro h
    exact bond_ne_out e (hf (he _ (Sym2.out_fst_mem _)) (he _ (Sym2.out_snd_mem _)) h)⟩

private theorem mapBondOn_inj {V U : Type} (f : V → U) (S : Finset V) (hf : Set.InjOn f ↑S)
    {e₁ e₂ : Bond V} (h₁ : ∀ x ∈ e₁.val, x ∈ S) (h₂ : ∀ x ∈ e₂.val, x ∈ S)
    (h : mapBondOn f S hf e₁ h₁ = mapBondOn f S hf e₂ h₂) : e₁ = e₂ := by
  have hRep₁ : e₁.val = Sym2.mk e₁.val.out.1 e₁.val.out.2 := (Quot.out_eq e₁.val).symm
  have hRep₂ : e₂.val = Sym2.mk e₂.val.out.1 e₂.val.out.2 := (Quot.out_eq e₂.val).symm
  have hMap : Sym2.map f e₁.val = Sym2.map f e₂.val := congrArg Subtype.val h
  rw [hRep₁, hRep₂, Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hMap
  apply Subtype.ext
  rw [hRep₁, hRep₂, Sym2.eq_iff]
  have h₁a := h₁ _ (Sym2.out_fst_mem e₁.val)
  have h₁b := h₁ _ (Sym2.out_snd_mem e₁.val)
  have h₂a := h₂ _ (Sym2.out_fst_mem e₂.val)
  have h₂b := h₂ _ (Sym2.out_snd_mem e₂.val)
  rcases hMap with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨hf h₁a h₂a ha, hf h₁b h₂b hb⟩
  · exact Or.inr ⟨hf h₁a h₂b ha, hf h₁b h₂a hb⟩

private theorem bondTerm_repeat_eq {d n : ℕ} (ω : Disorder (Torus d n))
    (σ : Config (Torus d n)) {e : Bond (Lattice d)} {b : Bond (Torus d n)}
    (hb : b.val = Sym2.map (residue n) e.val) :
    repeatDisorder ω (.inl e) *
        spin (fun x => σ (residue n x)) e.val.out.1 *
        spin (fun x => σ (residue n x)) e.val.out.2 =
      ω (.inl b) * spin σ b.val.out.1 * spin σ b.val.out.2 := by
  have hRep : e.val = Sym2.mk e.val.out.1 e.val.out.2 := (Quot.out_eq e.val).symm
  have hPair := (Quot.out_eq b.val).trans (hb.trans (congrArg (Sym2.map (residue n)) hRep))
  have hOrientation :
      b.val.out.1 = residue n e.val.out.1 ∧ b.val.out.2 = residue n e.val.out.2 ∨
      b.val.out.1 = residue n e.val.out.2 ∧ b.val.out.2 = residue n e.val.out.1 :=
    Sym2.eq_iff.mp (hPair.trans (Sym2.map_mk _ _ _))
  have hω : repeatDisorder ω (.inl e) = ω (.inl b) := by
    rw [repeatDisorder, ← hb, bondValue, dite_eq_left b.2]
  rw [hω]
  rcases hOrientation with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [h₁, h₂, spin]
  · simp only [h₁, h₂, spin]
    ring

theorem localExponent_latticeCutoff_repeat_eq_torus {d n R : ℕ}
    (Λ : Finset (Lattice d)) (hn : 2 * R < n + 2)
    (hInj : Set.InjOn (residue (d := d) n) ↑(latticeCutoffSites Λ R))
    (ω : Disorder (Torus d n)) (σ : Config (Torus d n)) :
    localExponent Λ (cutoffDisorder latticeRadius R (repeatDisorder ω))
      (fun x => σ (residue n x)) =
    localExponent (Λ.image (residue n)) (cutoffDisorder residueSize R ω) σ := by
  rw [localExponent_latticeCutoff_eq_sum, localExponent_torusCutoff_eq_sum]
  congr 1
  · let r (e : Bond (Lattice d)) (he : e ∈ latticeCutoffBonds Λ R) :=
      mapBondOn (residue n) (latticeCutoffSites Λ R) hInj e
        (latticeCutoffBonds_within he)
    change (∑ e ∈ latticeCutoffBonds Λ R,
        repeatDisorder ω (.inl e) * spin (fun x => σ (residue n x)) e.val.out.1 *
          spin (fun x => σ (residue n x)) e.val.out.2) =
      ∑ b ∈ torusCutoffBonds (Λ.image (residue n)) R,
        ω (.inl b) * spin σ b.val.out.1 * spin σ b.val.out.2
    refine Finset.sum_bij r ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨hMeet, hShort⟩ := mem_latticeCutoffBonds.mp he
      refine mem_torusCutoffBonds.mpr ⟨?_, ?_⟩
      · obtain ⟨x, hx, hxBond⟩ := hMeet
        refine ⟨residue n x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
        exact Sym2.mem_map.mpr ⟨x, hxBond, rfl⟩
      · have hRep : (r e he).val =
            Sym2.mk (residue n e.val.out.1) (residue n e.val.out.2) := by
          change Sym2.map (residue n) e.val = _
          exact (congrArg (Sym2.map (residue n)) (Quot.out_eq e.val).symm).trans
            (Sym2.map_mk _ _ _)
        rw [bondRadius_eq residueSize residueSize_neg hRep, ← residue_sub,
          residueSize_residue_of_short hn hShort]
        exact hShort
    · intro e₁ h₁ e₂ h₂ h
      exact mapBondOn_inj _ _ hInj _ _ h
    · intro b hb
      obtain ⟨⟨xbar, hxbar, hxBond⟩, hShort⟩ := mem_torusCutoffBonds.mp hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hxbar
      obtain ⟨ybar, hPair⟩ := Sym2.mem_iff_exists.mp hxBond
      let z := shortestRepresentative (ybar - residue n x)
      let y := x + z
      have hy : residue n y = ybar := by
        rw [show y = x + z from rfl, residue_add]
        rw [show z = shortestRepresentative (ybar - residue n x) from rfl,
          residue_shortestRepresentative]
        abel
      have hNe : x ≠ y := by
        intro h
        apply b.2
        rw [hPair, Sym2.mk_isDiag_iff, ← hy, h]
      let e : Bond (Lattice d) := ⟨Sym2.mk x y, Sym2.mk_isDiag_iff.not.mpr hNe⟩
      have he : e ∈ latticeCutoffBonds Λ R := by
        refine mem_latticeCutoffBonds.mpr ⟨⟨x, hx, Sym2.mem_iff.mpr (Or.inl rfl)⟩, ?_⟩
        rw [bondRadius_eq latticeRadius latticeRadius_neg (show e.val = Sym2.mk x y from rfl)]
        have hSize : latticeRadius (y - x) = residueSize (ybar - residue n x) := by
          have hz : y - x = z := by
            dsimp [y]
            abel
          rw [hz]
          rfl
        rw [hSize]
        exact (bondRadius_eq residueSize residueSize_neg hPair) ▸ hShort
      refine ⟨e, he, Subtype.ext ?_⟩
      change Sym2.map (residue n) (Sym2.mk x y) = b.val
      rw [Sym2.map_mk, hy, hPair]
    · intro e he
      exact bondTerm_repeat_eq ω σ (e := e) (b := r e he) rfl
  · rw [Finset.sum_image]
    · rfl
    · intro x hx y hy h
      exact hInj (mem_latticeCutoffSites_self hx) (mem_latticeCutoffSites_self hy) h

theorem eventually_latticeCutoffSites_embed {d : ℕ} (Λ W : Finset (Lattice d)) (R : ℕ) :
    ∀ᶠ n in atTop, 2 * R < n + 2 ∧
      Set.InjOn (residue (d := d) n) ↑(latticeCutoffSites Λ R ∪ W) := by
  filter_upwards [eventually_ge_atTop (2 * R),
    eventually_residue_injective (latticeCutoffSites Λ R ∪ W)] with n hn hInj
  exact ⟨by omega, hInj⟩

theorem localExponent_latticeCutoff_congr {d : ℕ} (Λ : Finset (Lattice d))
    (R : ℕ) (ω : Disorder (Lattice d)) {σ τ : Config (Lattice d)}
    (h : ∀ x ∈ latticeCutoffSites Λ R, σ x = τ x) :
    localExponent Λ (cutoffDisorder latticeRadius R ω) σ =
      localExponent Λ (cutoffDisorder latticeRadius R ω) τ := by
  rw [localExponent_latticeCutoff_eq_sum, localExponent_latticeCutoff_eq_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    have hWithin := latticeCutoffBonds_within he
    simp only [spin, h _ (hWithin _ (Sym2.out_fst_mem _)),
      h _ (hWithin _ (Sym2.out_snd_mem _))]
  · apply Finset.sum_congr rfl
    intro x hx
    simp only [spin, h x (mem_latticeCutoffSites_self hx)]

private def residueOnRegion {d : ℕ} (n : ℕ) (Λ : Finset (Lattice d))
    (h : Set.InjOn (residue (d := d) n) ↑Λ) : Λ ≃ (Λ.image (residue n) : Finset (Torus d n)) :=
  Equiv.ofBijective
    (fun x => ⟨residue n x, Finset.mem_image.mpr ⟨x, x.2, rfl⟩⟩)
    ⟨fun x y hxy => Subtype.ext (h x.2 y.2 (congrArg Subtype.val hxy)),
      by
        intro y
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

private def cutoffConfigEquiv {d : ℕ} (n : ℕ) (Λ : Finset (Lattice d))
    (h : Set.InjOn (residue (d := d) n) ↑Λ) :
    Config Λ ≃ Config (Λ.image (residue n) : Finset (Torus d n)) :=
  (residueOnRegion n Λ h).arrowCongr (Equiv.refl Bool)

private theorem cutoffConfigEquiv_apply {d : ℕ} (n : ℕ) {Λ : Finset (Lattice d)}
    (hInj : Set.InjOn (residue (d := d) n) ↑Λ) (s : Config Λ) {x : Lattice d} (hx : x ∈ Λ) :
    cutoffConfigEquiv n Λ hInj s
      ⟨residue n x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩ = s ⟨x, hx⟩ := by
  let e := residueOnRegion n Λ hInj
  change s (e.symm (e ⟨x, hx⟩)) = _
  rw [e.symm_apply_apply]

private theorem resample_cutoff_periodize {d n : ℕ}
    {Λ S : Finset (Lattice d)} (hS : Λ ⊆ S) (hSInj : Set.InjOn (residue (d := d) n) ↑S)
    (hΛInj : Set.InjOn (residue (d := d) n) ↑Λ) (s : Config Λ) (ζ : Config (Torus d n))
    (x : Lattice d) (hx : x ∈ S) :
    resample Λ s (fun y => ζ (residue n y)) x =
      resample (Λ.image (residue n)) (cutoffConfigEquiv n Λ hΛInj s) ζ (residue n x) := by
  by_cases h : x ∈ Λ
  · have hBar : residue n x ∈ Λ.image (residue n) := Finset.mem_image.mpr ⟨x, h, rfl⟩
    simp only [resample, dite_eq_left h, dite_eq_left hBar]
    exact (cutoffConfigEquiv_apply n hΛInj s h).symm
  · have hBar : residue n x ∉ Λ.image (residue n) := by
      intro hb
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hb
      exact h ((hSInj (hS hy) hx hyx) ▸ hy)
    simp only [resample, dite_eq_right h, dite_eq_right hBar]

private theorem normalized_sum_eq_of_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (p u : I → ℝ) (q v : J → ℝ)
    (hp : ∀ i, p i = q (e i)) (hu : ∀ i, u i = v (e i)) :
    (∑ i, Real.exp (p i) * u i) / (∑ i, Real.exp (p i)) =
      (∑ j, Real.exp (q j) * v j) / (∑ j, Real.exp (q j)) := by
  simp only [hp, hu]
  have hSum (g : J → ℝ) : (∑ i, g (e i)) = ∑ j, g j := e.sum_comp g
  rw [hSum (fun j => Real.exp (q j) * v j), hSum (fun j => Real.exp (q j))]

theorem integral_gibbsUpdate_eq_of_equiv {V U : Type}
    [MeasurableSingletonClass (Config V)] [MeasurableSingletonClass (Config U)]
    {Λ : Finset V} {Δ : Finset U} {ω : Disorder V} {ν : Disorder U}
    {ζ : Config V} {η : Config U} {f : Config V → ℝ} {g : Config U → ℝ}
    (e : Config Λ ≃ Config Δ)
    (hEnergy : ∀ i, localExponent Λ ω (resample Λ i ζ) =
      localExponent Δ ν (resample Δ (e i) η))
    (hTest : ∀ i, f (resample Λ i ζ) = g (resample Δ (e i) η)) :
    (∫ σ, f σ ∂(gibbsUpdate Λ ω ζ : Measure (Config V))) =
      ∫ σ, g σ ∂(gibbsUpdate Δ ν η : Measure (Config U)) := by
  rw [gibbsUpdate_integral, gibbsUpdate_integral]
  exact normalized_sum_eq_of_equiv e _ _ _ _ hEnergy hTest

theorem integral_gibbsUpdate_latticeCutoff_repeat_eq_torus {d n R : ℕ}
    (Λ W : Finset (Lattice d)) (hn : 2 * R < n + 2)
    (hInj : Set.InjOn (residue (d := d) n) ↑(latticeCutoffSites Λ R ∪ W))
    (ω : Disorder (Torus d n)) (ζ : Config (Torus d n))
    (f : Config (Lattice d) → ℝ)
    (hf : ∀ σ τ, (∀ x ∈ W, σ x = τ x) → f σ = f τ) :
    (∫ σ, f σ ∂(gibbsUpdate Λ (cutoffDisorder latticeRadius R (repeatDisorder ω))
      (fun x => ζ (residue n x)) : Measure (Config (Lattice d)))) =
    ∫ σ, f (fun x => σ (residue n x)) ∂(gibbsUpdate (Λ.image (residue n))
      (cutoffDisorder residueSize R ω) ζ : Measure (Config (Torus d n))) := by
  let S := latticeCutoffSites Λ R ∪ W
  have hΛ : Λ ⊆ S := fun _ hx => Finset.mem_union_left _ (mem_latticeCutoffSites_self hx)
  have hΛInj : Set.InjOn (residue (d := d) n) ↑Λ := fun _ hx _ hy he => hInj (hΛ hx) (hΛ hy) he
  have hSitesInj : Set.InjOn (residue (d := d) n) ↑(latticeCutoffSites Λ R) :=
    fun _ hx _ hy he => hInj (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) he
  let e := cutoffConfigEquiv n Λ hΛInj
  let resampleL (s : Config Λ) := resample Λ s (fun x => ζ (residue n x))
  let resampleT (s : Config (Λ.image (residue n) : Finset (Torus d n))) :=
    resample (Λ.image (residue n)) s ζ
  have hAgree (s : Config Λ) (x : Lattice d) (hx : x ∈ S) :
      resampleL s x = resampleT (e s) (residue n x) :=
    resample_cutoff_periodize hΛ hInj hΛInj s ζ x hx
  have hEnergy (s : Config Λ) :
      localExponent Λ (cutoffDisorder latticeRadius R (repeatDisorder ω)) (resampleL s) =
      localExponent (Λ.image (residue n)) (cutoffDisorder residueSize R ω) (resampleT (e s)) :=
    (localExponent_latticeCutoff_congr Λ R (repeatDisorder ω)
      (fun x hx => hAgree s x (Finset.mem_union_left _ hx))).trans
      (localExponent_latticeCutoff_repeat_eq_torus Λ hn hSitesInj ω (resampleT (e s)))
  have hTest (s : Config Λ) :
      f (resampleL s) = f (fun x => resampleT (e s) (residue n x)) :=
    hf _ _ (fun x hx => hAgree s x (Finset.mem_union_right _ hx))
  exact integral_gibbsUpdate_eq_of_equiv e hEnergy hTest

end

end SpinGlass
