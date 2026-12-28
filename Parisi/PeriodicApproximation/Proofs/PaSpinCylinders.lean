module
public import Parisi.PeriodicApproximation.Statements.Pairs

namespace Parisi.PeriodicApproximation.Proofs

private lemma norm_sign_eq_one (b : Bool) : ‖Parisi.sign b‖ = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma continuous_sign_coord {d : Dim} (z : Lattice d) :
    Continuous (fun s : Spin (Lattice d) => Parisi.sign (s z)) :=
  (continuous_of_discreteTopology (f := Parisi.sign)).comp (continuous_apply z)

private lemma paUnit_sign_coord {d : Dim} (x y z : Lattice d)
    (hz : z ∈ ({x, y} : Finset (Lattice d))) :
    PaUnitCylinder ({x, y} : Finset (Lattice d)) (fun s => Parisi.sign (s z)) := by
  refine ⟨continuous_sign_coord z, ?_, ?_⟩
  · intro s t h
    exact congrArg Parisi.sign (h z hz)
  · intro s
    exact (norm_sign_eq_one _).le

private lemma paUnit_sign_prod {d : Dim} (x y : Lattice d) :
    PaUnitCylinder ({x, y} : Finset (Lattice d))
      (fun s => Parisi.sign (s x) * Parisi.sign (s y)) := by
  refine ⟨(continuous_sign_coord x).mul (continuous_sign_coord y), ?_, ?_⟩
  · intro s t h
    have hx : s x = t x := h x (Finset.mem_insert_self x _)
    have hy : s y = t y := h y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    show Parisi.sign (s x) * Parisi.sign (s y) = Parisi.sign (t x) * Parisi.sign (t y)
    rw [hx, hy]
  · intro s
    show ‖Parisi.sign (s x) * Parisi.sign (s y)‖ ≤ 1
    rw [norm_mul, norm_sign_eq_one, norm_sign_eq_one, mul_one]

public theorem PaSpinCylinders : Parisi.PaSpinCylindersStatement := by
  intro d x y
  refine ⟨?_, ?_, paUnit_sign_prod x y⟩
  · exact paUnit_sign_coord x y x (Finset.mem_insert_self x _)
  · exact paUnit_sign_coord x y y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))

end Parisi.PeriodicApproximation.Proofs
