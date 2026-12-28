module
public import Parisi.TaylorExpansion.Statements.Growth

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem rep_of_small (F : Form d L) (n R : ℕ) (hF : F.Small n R) :
    tayRep n F.width R 1 F.value := by
  unfold tayRep
  exact ⟨F, hF.1, le_rfl, hF.2, rfl⟩

private theorem even_mul3 {r : Torus d L} (c : ℝ) (f g h : Field d L)
    (hf : IsOdd r f) (hg : IsOdd r g) (hh : IsEven r h) :
    IsEven r (fun σ x => c * (f σ x * g σ x * h σ x)) := by
  intro σ x
  show c * (f (flipped σ (x + x + r)) x * g (flipped σ (x + x + r)) x *
      h (flipped σ (x + x + r)) x) = c * (f σ x * g σ x * h σ x)
  rw [hf σ x, hg σ x, hh σ x]
  ring

private theorem scale_pos (m : ℕ) : 0 < tayGScale m := by
  unfold tayGScale
  positivity

private theorem scale_bound (m k : ℕ) (hk : k + 1 < 2 * m) :
    1 * 2 * (4:ℝ) ^ k ≤ tayGScale m := by
  have h1 : (4:ℝ) ^ (k + 1) ≤ tayGScale m := by
    unfold tayGScale
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (4:ℝ) ^ (k + 1) = 4 * 4 ^ k := by
    rw [pow_succ]
    ring
  have h3 : (0:ℝ) ≤ 4 ^ k := by positivity
  linarith

private theorem mass_bound (m k : ℕ) (hk : k + 1 < 2 * m) :
    |(tayGScale m)⁻¹| * (1 * 2 * (4:ℝ) ^ k) ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (scale_pos m)), inv_mul_le_iff₀ (scale_pos m), mul_one]
  exact scale_bound m k hk

public theorem TayGMultiplier : Parisi.TayGMultiplierStatement := by
  intro d L hf hfac hprod N m n v R b s hN a w hlen hslots
  obtain ⟨_, _, _, hs, hb, hr, hOK, _, _, _, _⟩ := hN
  obtain ⟨_, hsm, hodd, _⟩ := hOK
  have hA := hslots a (List.mem_cons.mpr (Or.inl rfl))
  have hW : tayGSlots (n + 4 * m) w := fun x hx => hslots x (List.mem_cons_of_mem a hx)
  have hk : w.length + 1 < 2 * m := by
    have := hlen
    simp only [List.length_cons] at this
    omega

  have hIn : tayRep (n + 4 * m) N.input.width (4 * R + 1) 1 N.input.value :=
    hf.1 n N.input.width (2 * R) (n + 4 * m) N.input.width (4 * R + 1) 1 1 N.input.value
      (rep_of_small N.input n (2 * R) hsm) (by omega) le_rfl (by omega) le_rfl
  have hPhi := hfac b s a (n + 4 * m) R hs hb hr hA.1 hA.2.1
  have hPhiR : tayRep (n + 4 * m) 1 (4 * R + 1) 2 (tayGPhi b s a) := hPhi.1.1
  have hWd := hprod b s w (n + 4 * m) R hs hb hr hW

  have hP1 := hf.2.2.2.2.1 (n + 4 * m) N.input.width 1 (4 * R + 1) 1 2
    N.input.value (tayGPhi b s a) hIn hPhiR
  have hP2 := hf.2.2.2.2.1 (n + 4 * m) (N.input.width + 1) (2 * w.length) (4 * R + 1)
    (1 * 2) (4 ^ w.length) _ _ hP1 hWd.1

  have hS := hf.2.2.2.2.2.1 (n + 4 * m) (N.input.width + 1 + 2 * w.length) (4 * R + 1)
    (1 * 2 * 4 ^ w.length) (tayGScale m)⁻¹ _ hP2
  have hF := hf.1 (n + 4 * m) (N.input.width + 1 + 2 * w.length) (4 * R + 1)
    (n + 4 * m) (N.input.width + 4 * m) (4 * R + 1)
    (|(tayGScale m)⁻¹| * (1 * 2 * 4 ^ w.length)) 1 _ hS le_rfl (by omega) le_rfl
    (mass_bound m w.length hk)
  obtain ⟨F, hV, hwF, hmF, hvF⟩ := hF
  refine ⟨F, ?_⟩
  unfold tayGMultiplier Form.Small
  refine ⟨⟨hV, hmF⟩, hwF, ?_, ?_⟩
  · rw [hvF]
    exact even_mul3 (tayGScale m)⁻¹ N.input.value (tayGPhi b s a)
      (fun σ y => tayWord w (y + b) s σ) hodd hPhi.1.2 hWd.2
  · intro σ y
    rw [hvF]
    show tayGScale m * ((tayGScale m)⁻¹ *
      (N.input.value σ y * tayGPhi b s a σ y * tayWord w (y + b) s σ)) = _
    exact mul_inv_cancel_left₀ (scale_pos m).ne' _

end Parisi.TaylorExpansion.Proofs
