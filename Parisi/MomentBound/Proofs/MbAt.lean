module
public import Parisi.MomentBound.Statements.Tests

namespace Parisi.MomentBound.Proofs

private theorem addLeft_isometry {d : Parisi.Dim} {L : Parisi.Side}
    (hG : Parisi.Contracts.GeometryStatement) (x : Parisi.Torus d L) :
    ∀ a b : Parisi.Torus d L,
      Parisi.torusDist (Equiv.addLeft x a) (Equiv.addLeft x b) = Parisi.torusDist a b := by
  intro a b
  obtain ⟨_, _, _, _, htr, _, _, _⟩ := (hG d).2.2 L
  show Parisi.torusDist (x + a) (x + b) = Parisi.torusDist a b
  rw [add_comm x a, add_comm x b]
  exact htr a b x

private theorem comp_addLeft_eq_move {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    (fun a => σ a ∘ Equiv.addLeft x) = Parisi.Spatial.move σ x := rfl

public theorem MbAt : Parisi.MbAtStatement := by
  unfold Parisi.MbAtStatement Parisi.mbAt
  intro hG p d L i m hA hFirst hMove x
  obtain ⟨_, _, _, _, _, _, _, hPerm⟩ := hA

  have hTest : Parisi.Spatial.First 2 (fun σ => |Parisi.mbX d L σ 0| ^ (2 * m)) := by
    intro σ τ h
    exact congrArg (fun y => |y| ^ (2 * m)) (hFirst 0 σ τ h)

  have key := hPerm i ∅ 2 (fun σ => |Parisi.mbX d L σ 0| ^ (2 * m)) hTest
    (Equiv.addLeft x) (addLeft_isometry hG x)
  rw [Finset.image_empty] at key

  have hpt : ∀ σ : Parisi.Spatial.Config d L,
      |Parisi.mbX d L σ x| ^ (2 * m) =
        (fun σ' => |Parisi.mbX d L σ' 0| ^ (2 * m)) (fun a => σ a ∘ Equiv.addLeft x) := by
    intro σ
    rw [comp_addLeft_eq_move σ x]
    show |Parisi.mbX d L σ x| ^ (2 * m) = |Parisi.mbX d L (Parisi.Spatial.move σ x) 0| ^ (2 * m)
    rw [hMove σ x]
  have hlhs : Parisi.Spatial.expect p i ∅ (fun σ => |Parisi.mbX d L σ x| ^ (2 * m)) =
      Parisi.Spatial.expect p i ∅
        (fun σ => (fun σ' => |Parisi.mbX d L σ' 0| ^ (2 * m)) (fun a => σ a ∘ Equiv.addLeft x)) :=
    congrArg (Parisi.Spatial.expect p i ∅) (funext hpt)
  have hM : Parisi.Spatial.expect p i ∅ (fun σ => |Parisi.mbX d L σ 0| ^ (2 * m)) =
      Parisi.mbM p d L i m := rfl
  exact hlhs.trans (key.trans hM)

end Parisi.MomentBound.Proofs
