module
public import Parisi.GibbsSpecification.Statements.Range

namespace Parisi.GibbsSpecification.Proofs

open Filter Set

private theorem eventually_mem_signed_iff (hS : Parisi.GSShortStatement) (d : Parisi.Dim)
    (z : Parisi.Lattice d) :
    ∀ᶠ n : ℕ in atTop,
      (SpinGlass.residue n z ∈ Set.range (Parisi.gsSigned (Parisi.gsTorusStep d n))) ↔
        z ∈ Set.range (Parisi.gsSigned (Parisi.gsLatticeStep d)) := by
  have hinj := SpinGlass.eventually_residue_injective (d := d.val)
    (insert z (Finset.univ.image (Parisi.gsSigned (Parisi.gsLatticeStep d))))
  filter_upwards [hinj, eventually_gt_atTop 0] with n hn hpos
  constructor
  · rintro ⟨a, ha⟩
    have hzS : z ∈ ((insert z (Finset.univ.image
        (Parisi.gsSigned (Parisi.gsLatticeStep d))) : Finset _) : Set _) :=
      Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    have haS : Parisi.gsSigned (Parisi.gsLatticeStep d) a ∈
        ((insert z (Finset.univ.image
          (Parisi.gsSigned (Parisi.gsLatticeStep d))) : Finset _) : Set _) :=
      Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    have hres : SpinGlass.residue n (Parisi.gsSigned (Parisi.gsLatticeStep d) a) =
        Parisi.gsSigned (Parisi.gsTorusStep d n) a := ((hS d a).2 n hpos).1
    have heq : SpinGlass.residue n z =
        SpinGlass.residue n (Parisi.gsSigned (Parisi.gsLatticeStep d) a) := by
      rw [hres, ha]
    exact ⟨a, (hn hzS haS heq).symm⟩
  · rintro ⟨a, ha⟩
    subst ha
    exact ⟨a, ((hS d a).2 n hpos).1.symm⟩

public theorem GSLocalKernel : Parisi.GSLocalKernelStatement := by
  intro hS d z
  filter_upwards [eventually_mem_signed_iff hS d z] with n hn
  unfold Parisi.gsKs Parisi.gsK
  by_cases h : z ∈ Set.range (Parisi.gsSigned (Parisi.gsLatticeStep d))
  · have h' := hn.2 h
    simp only [h, h', ↓reduceIte]
  · have h' := mt hn.1 h
    simp only [h, h', ↓reduceIte]

end Parisi.GibbsSpecification.Proofs

namespace Parisi

public theorem GSLocalKernel : GSLocalKernelStatement :=
  GibbsSpecification.Proofs.GSLocalKernel

end Parisi
