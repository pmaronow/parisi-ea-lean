module
public import Parisi.GibbsSpecification.Statements.Coordinates

namespace Parisi.GibbsSpecification.Proofs

private theorem codec_coupling_ne_zero (p : Parameters) (d : Dim) : coupling p d ≠ 0 := by
  unfold coupling
  have hd : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  have h2 : (0 : ℝ) < 2 * (d.val : ℝ) := by linarith
  exact (Real.sqrt_pos.2 (div_pos p.ht h2)).ne'

private theorem codec_bondValue_eq {α : Type} (w : SpinGlass.Disorder α) (e : Sym2 α)
    (h : ¬ e.IsDiag) : SpinGlass.bondValue w e = w (Sum.inl ⟨e, h⟩) := by
  unfold SpinGlass.bondValue
  simp [h]

private theorem codec_pair_not_diag {d : Dim} {V : Type} [AddCommGroup V]
    (e : Axis d → V) (he : ∀ i, e i ≠ 0) (x : V) (i : Axis d) :
    ¬ (gsPair e (x, i)).IsDiag := by
  intro h
  apply he i
  have h' : x = x + e i := Sym2.mk_isDiag_iff.1 h
  simpa using h'.symm

public theorem GSCodec : Parisi.GSCodecStatement := by
  intro p d V _ e hgd
  obtain ⟨-, he, hinj⟩ := hgd
  have hc : coupling p d ≠ 0 := codec_coupling_ne_zero p d
  refine ⟨fun ω => ?_, fun w hw => ?_⟩
  ·
    funext x j
    cases j with
    | none => rfl
    | some i =>
      have hnd := codec_pair_not_diag e he x i
      show SpinGlass.bondValue (gsPad p e ω) (gsPair e (x, i)) / coupling p d = ω x (some i)
      rw [codec_bondValue_eq (gsPad p e ω) (gsPair e (x, i)) hnd]
      simp only [gsPad, Sum.elim_inl]
      rw [Function.Injective.extend_apply hinj]
      exact mul_div_cancel_left₀ _ hc
  ·
    funext b
    rcases b with b | x
    · by_cases hb : b.val ∈ Set.range (gsPair e)
      · obtain ⟨a, ha⟩ := hb
        have hv : SpinGlass.bondValue w (gsPair e a) = w (Sum.inl b) := by
          rw [ha, codec_bondValue_eq w b.val b.2]
        show gsPad p e (gsRead p e w) (Sum.inl b) = w (Sum.inl b)
        simp only [gsPad, Sum.elim_inl]
        rw [← ha, Function.Injective.extend_apply hinj]
        show coupling p d * (SpinGlass.bondValue w (gsPair e a) / coupling p d) = w (Sum.inl b)
        rw [hv]
        field_simp
      · have hb' : ¬ ∃ a, gsPair e a = b.val := hb
        show gsPad p e (gsRead p e w) (Sum.inl b) = w (Sum.inl b)
        simp only [gsPad, Sum.elim_inl]
        rw [Function.extend_apply' _ _ _ hb']
        exact (hw b hb).symm
    · rfl

end Parisi.GibbsSpecification.Proofs

namespace Parisi

public theorem GSCodec : GSCodecStatement :=
  Parisi.GibbsSpecification.Proofs.GSCodec

end Parisi
