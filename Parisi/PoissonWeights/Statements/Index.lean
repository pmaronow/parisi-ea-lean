module
public import Parisi.Cascade.Defs
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ChildLabel

@[expose] public section
noncomputable section
open MeasureTheory OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.PoissonWeights
open Cascade

variable {r : ℕ}

def pad (m : Fin r → ℝ) (i : ℕ) : ℝ := if h : i < r then m ⟨i, h⟩ else 0

def rootCloud (ω : Forest (r+1)) : Cloud := ω 0 Fin.elim0

def below (ω : Forest (r+1)) (n k : ℕ) : Forest r :=
  fun i β => ω i.succ (Fin.cons (Nat.pair n k) β)

def pack : (r : ℕ) → Forest r → LabeledTree r
  | 0, _ => PUnit.unit
  | r+1, ω => (rootCloud ω, fun n k => pack r (below ω n k))

def encode : (r : ℕ) → Branches r ≃ LabeledLeaf r
  | 0 => Equiv.ofUnique _ PUnit
  | r+1 => (Fin.consEquiv (fun _ : Fin (r+1) => ℕ)).symm.trans
      (Equiv.prodCongr Nat.pairEquiv.symm (encode r))

def raw (r : ℕ) : Forest r → RawTree r := labeledTreeForget r ∘ pack r

end Parisi.PoissonWeights
