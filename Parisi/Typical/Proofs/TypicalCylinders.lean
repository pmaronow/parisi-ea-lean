module
public import Parisi.Typical.Statements.Regression

namespace Parisi.Typical.Proofs

private lemma tcEntry {C : ℝ} (i j : ℕ) :
    Continuous (fun R : Parisi.Overlaps C => (R i j).val) :=
  continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))

private lemma tcSignedEntry {C : ℝ} (i j : ℕ) :
    Continuous (fun R : Parisi.Overlaps C => Parisi.signed (R i j).val) := by
  unfold Parisi.signed
  exact continuous_projIcc.comp (tcEntry i j)

private lemma tcPairs {C : ℝ} {n : ℕ} :
    Continuous (fun R : Parisi.Overlaps C =>
      fun i : Parisi.Local.Pairs n => Parisi.signed (R i.val.1.val i.val.2.val).val) := by
  apply continuous_pi
  intro i
  exact tcSignedEntry i.val.1.val i.val.2.val

private lemma tcOld {c : ℝ} {n : ℕ} (g : C(Parisi.Typical.Upper n, ℝ)) :
    Continuous (Parisi.Typical.old (c := c) g) := by
  unfold Parisi.Typical.old Parisi.Local.readOff Parisi.Typical.extendTest
  exact g.continuous.comp tcPairs

private lemma tcFourier (p : Parisi.Parameters) (ω : ℝ) {C : ℝ} (i j : ℕ) :
    Continuous (fun R : Parisi.Overlaps C => Parisi.Local.fourier p ω (R i j).val) := by
  unfold Parisi.Local.fourier
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul (tcEntry i j))).mul continuous_const)

private lemma tcWave {c : ℝ} (p : Parisi.Parameters) (n : ℕ) (ω : ℝ) :
    Continuous (Parisi.Typical.wave (c := c) p n ω) := by
  unfold Parisi.Typical.wave
  have h1 : Continuous (fun R : Parisi.Overlaps c =>
      (n : ℂ) * Parisi.Local.fourier p ω (R 0 n).val) :=
    continuous_const.mul (tcFourier p ω 0 n)
  have h2 : Continuous (fun R : Parisi.Overlaps c =>
      ∑ j ∈ Finset.Ico 1 n, Parisi.Local.fourier p ω (R 0 j).val) :=
    continuous_finsetSum _ fun j _ => tcFourier p ω 0 j
  exact h1.sub h2

public theorem TypicalCylinders : Parisi.TypicalCylindersStatement := by
  unfold Parisi.TypicalCylindersStatement
  intro c p n g ω
  exact ⟨tcOld g, tcWave p n ω⟩

end Parisi.Typical.Proofs
