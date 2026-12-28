module
public import Parisi.WeakLaws.Statements.Density
public import Parisi.WeakLaws.Statements.Topology

@[expose] public section
noncomputable section
namespace Parisi

def wlMonomials (k : ℕ) : Set C(Fin k → Law Signed, ℝ) :=
  {g | ∃ (n : ℕ) (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ)),
    ∀ M, g M = evalProduct j f M}

def wlMomentContinuousStatement : Prop :=
  ∀ k n (j : Fin n → Fin k) (f : Fin n → C(Signed, ℝ)), Continuous (evalProduct j f)

def wlMomentMulStatement : Prop :=
  ∀ k : ℕ, ∀ u ∈ wlMonomials k, ∀ v ∈ wlMonomials k, u * v ∈ wlMonomials k

def wlMomentSeparateStatement : Prop :=
  ∀ (k : ℕ) (M N : Fin k → Law Signed), M ≠ N →
    ∃ u ∈ wlMonomials k, u M ≠ u N

def wlMomentFamilyStatement : Prop :=
  ∀ k : ℕ, wlFamily (wlMonomials k)

def wlMomentTestsStatement : Prop :=
  ∀ k (P : Dim → Law (Fin k → Law Signed)) (Q : Law (Fin k → Law Signed)),
    (∀ g ∈ wlMonomials k, wlTest P Q g) ↔ TestMoments P Q

def wlMomentsStatement : Prop :=
  ∀ k (P : Dim → Law (Fin k → Law Signed)) (Q : Law (Fin k → Law Signed)),
    WeakTests P Q ↔ TestMoments P Q

end Parisi
