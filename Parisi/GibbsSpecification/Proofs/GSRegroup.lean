module
public import Parisi.GibbsSpecification.Statements.Energy

namespace Parisi.GibbsSpecification.Proofs

open Parisi

private theorem regroup_incident {V : Type} [AddCommGroup V] [DecidableEq V] (p : Parameters)
    (d : Dim) (A : Finset V) (ω : Disorder d V) (σ : Spin V) (e : Axis d → V) :
    (∑ x ∈ A, ∑ i : Axis d, (coupling p d * ω x (some i) * sign (σ x) * sign (σ (x + e i)) +
        if x - e i ∈ A then 0 else
          coupling p d * ω (x - e i) (some i) * sign (σ (x - e i)) * sign (σ x))) +
      ∑ x ∈ A, ω x none * sign (σ x) =
    ∑ x ∈ A, (ω x none * sign (σ x) + coupling p d * ∑ i : Axis d,
      (ω x (some i) * sign (σ x) * sign (σ (x + e i)) +
        if x - e i ∈ A then 0 else ω (x - e i) (some i) * sign (σ (x - e i)) * sign (σ x))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine (add_comm _ _).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private theorem regroup_univ {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (p : Parameters) (d : Dim) (ω : Disorder d V) (σ : Spin V) (e : Axis d → V) :
    (∑ x : V, ∑ i : Axis d, (coupling p d * ω x (some i) * sign (σ x) * sign (σ (x + e i)) +
        if x - e i ∈ (Finset.univ : Finset V) then 0 else
          coupling p d * ω (x - e i) (some i) * sign (σ (x - e i)) * sign (σ x))) +
      ∑ x : V, ω x none * sign (σ x) =
    ∑ x : V, (ω x none * sign (σ x) + coupling p d * ∑ i : Axis d,
      ω x (some i) * sign (σ x) * sign (σ (x + e i))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine (add_comm _ _).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

private theorem lattice_part (hExp : GSExpandedStatement) (hDir : GSDirectionsStatement) :
    ∀ (p : Parameters) (d : Dim) (A : Finset (Lattice d)) (ω : Disorder d (Lattice d)) σ,
      SpinGlass.localExponent A (gsPad p (gsLatticeStep d) ω) σ = localEnergy p ω A σ := by
  intro p d A ω σ
  rw [hExp p d (Lattice d) (gsLatticeStep d) ((hDir d).1) A ω σ]
  exact regroup_incident p d A ω σ (gsLatticeStep d)

private theorem torus_part (hExp : GSExpandedStatement) (hDir : GSDirectionsStatement) :
    ∀ (p : Parameters) (d : Dim) (n : ℕ) (hn : 0 < n)
      (ω : Disorder d (Torus d (gsSide n hn))) σ,
      SpinGlass.finiteExponent (gsPad p (gsTorusStep d n) ω) σ = energy p ω σ := by
  intro p d n hn ω σ
  have hfin := SpinGlass.localExponent_univ_eq_finiteExponent (gsPad p (gsTorusStep d n) ω) σ
  rw [← hfin, hExp p d (SpinGlass.Torus d.val n) (gsTorusStep d n) ((hDir d).2 n hn)
    Finset.univ ω σ]
  exact regroup_univ p d ω σ (gsTorusStep d n)

public theorem GSRegroup : Parisi.GSRegroupStatement := by
  intro hExp hDir
  exact ⟨lattice_part hExp hDir, torus_part hExp hDir⟩

end Parisi.GibbsSpecification.Proofs
