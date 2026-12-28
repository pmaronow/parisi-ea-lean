module
public import Parisi.OddIteration.Statements.Terminal

namespace Parisi.OddIteration.Proofs

open Parisi Parisi.Spatial

private def oitExtend {d : Dim} {L : Side} (n : ℕ)
    (g : (Finset.range n) → Spin (Torus d L)) : Config d L :=
  fun i => if h : i < n then g ⟨i, Finset.mem_range.2 h⟩ else fun _ => true

private lemma oitExtend_restrict {d : Dim} {L : Side} (n : ℕ) (σ : Config d L)
    (i : ℕ) (hi : i < n) :
    oitExtend n (fun a : Finset.range n => σ a.val) i = σ i := by
  simp [oitExtend, hi]

public theorem OiTPrefix : Parisi.oiTPrefixStatement := by
  unfold Parisi.oiTPrefixStatement
  intro d L n f hf
  refine ⟨fun g => f (oitExtend n g), ?_⟩
  intro σ
  show f σ = f (oitExtend n (fun a : Finset.range n => σ a.val))
  exact hf σ (oitExtend n (fun a : Finset.range n => σ a.val))
    (fun i hi => (oitExtend_restrict n σ i hi).symm)

end Parisi.OddIteration.Proofs
