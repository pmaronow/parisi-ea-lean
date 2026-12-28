module
public import Parisi.WeakLaws.Statements.Density

@[expose] public section
noncomputable section
namespace Parisi

def wlCylinders (C : ℝ) (k : ℕ) : Set C(Fin k → Overlaps C, ℝ) :=
  {f | ∃ (n : ℕ) (F : C(Fin k → Block C n, ℝ)),
    ∀ R, f R = F (fun i => block n (R i))}

def wlBlockPullStatement : Prop :=
  ∀ (C : ℝ) (k n : ℕ) (F : C(Fin k → Block C n, ℝ)),
    Continuous (fun R : Fin k → Overlaps C => F (fun i => block n (R i)))

def wlBlockLiftStatement : Prop :=
  ∀ (C : ℝ) (k m n : ℕ), m ≤ n → ∀ F : C(Fin k → Block C m, ℝ),
    ∃ G : C(Fin k → Block C n, ℝ), ∀ R : Fin k → Overlaps C,
      G (fun i => block n (R i)) = F (fun i => block m (R i))

def wlBlockCoordinateStatement : Prop :=
  ∀ (C : ℝ) (k : ℕ) (i : Fin k) (a b : ℕ),
    ∃ f ∈ wlCylinders C k, ∀ R, f R = (R i a b).val

def wlBlockMulStatement : Prop :=
  ∀ (C : ℝ) (k : ℕ), ∀ f ∈ wlCylinders C k, ∀ g ∈ wlCylinders C k,
    f * g ∈ wlCylinders C k

def wlBlockFamilyStatement : Prop :=
  ∀ (C : ℝ) (k : ℕ), wlFamily (wlCylinders C k)

def wlBlockTestsStatement : Prop :=
  ∀ (C : ℝ) (k : ℕ) (P : Dim → Law (Fin k → Overlaps C)) (Q : Law (Fin k → Overlaps C)),
    (∀ f ∈ wlCylinders C k, wlTest P Q f) ↔ TestBlocks P Q

def wlBlocksStatement : Prop :=
  ∀ (C : ℝ) (k : ℕ) (P : Dim → Law (Fin k → Overlaps C)) (Q : Law (Fin k → Overlaps C)),
    WeakTests P Q ↔ TestBlocks P Q

end Parisi
