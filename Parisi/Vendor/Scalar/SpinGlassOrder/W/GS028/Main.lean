-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

namespace SpinGlass.W.GS028

open SpinGlass.BP.GRID0 MeasureTheory Set
open scoped Classical

theorem main : SpinGlass.BP.GS.HessianTestBounds := by
  intro hK hC hSq V _ p hp r hr
  obtain ⟨-, -, -, -, -, -, -, -, hcont, -⟩ := hK.2.2 V p hp
  have hmap : Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦
      ((r, z) : ℝ × ((Bond V → ℝ) × (V → ℝ)))) :=
    continuous_const.prodMk continuous_id
  have hmem : ∀ z : (Bond V → ℝ) × (V → ℝ),
      ((r, z) : ℝ × ((Bond V → ℝ) × (V → ℝ))) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set _) :=
    fun z ↦ ⟨hr, mem_univ _⟩
  have hcomp := hcont.comp_continuous hmap hmem
  refine ⟨hcomp.snd.snd, fun b x ↦ ?_⟩
  obtain ⟨-, -, hcum, hDc, hCD, hRC, -⟩ := (hC hK V p hp).1 r hr b x
  have hDpsd : (p.hessian b r x).PosSemidef := by
    have h := hDc.add hcum
    rwa [sub_add_cancel] at h
  have hup : ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - p.hessian b r x).PosSemidef := by
    have h := hRC.add hCD
    rwa [sub_add_sub_cancel] at h
  obtain ⟨hsq, hent⟩ :=
    hSq V (p.hessian b r x) (Fintype.card V : ℝ) (Nat.cast_nonneg _) hDpsd hup
  exact ⟨hDpsd, hsq, hent⟩

end SpinGlass.W.GS028

end
