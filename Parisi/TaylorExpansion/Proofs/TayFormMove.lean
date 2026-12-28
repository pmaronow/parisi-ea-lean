module
public import Parisi.TaylorExpansion.Statements.Forms

namespace Parisi.TaylorExpansion.Proofs

variable {d : Parisi.Dim} {L : Parisi.Side}

private def shiftAtom (h : Parisi.Torus d L) (a : Parisi.Spatial.Atom d L) :
    Parisi.Spatial.Atom d L :=
  { scalar := a.scalar
    offsets := a.offsets.image (fun z => h + z)
    test := fun τ => a.test (Parisi.Spatial.move τ h) }

private def shiftForm (h : Parisi.Torus d L) (F : Parisi.Spatial.Form d L) :
    Parisi.Spatial.Form d L :=
  { width := F.width
    atoms := F.atoms.map (shiftAtom h) }

private theorem move_move (σ : Parisi.Spatial.Config d L) (x h : Parisi.Torus d L) :
    Parisi.Spatial.move (Parisi.Spatial.move σ x) h = Parisi.Spatial.move σ (x + h) := by
  funext i z
  simp only [Parisi.Spatial.move, add_assoc]

private theorem atom_term (h : Parisi.Torus d L) (σ : Parisi.Spatial.Config d L)
    (x : Parisi.Torus d L) (a : Parisi.Spatial.Atom d L) :
    (shiftAtom h a).scalar * (shiftAtom h a).test (Parisi.Spatial.move σ x)
      = a.scalar * a.test (Parisi.Spatial.move σ (x + h)) := by
  show a.scalar * a.test (Parisi.Spatial.move (Parisi.Spatial.move σ x) h)
      = a.scalar * a.test (Parisi.Spatial.move σ (x + h))
  rw [move_move]

private theorem shiftForm_value (h : Parisi.Torus d L) (F : Parisi.Spatial.Form d L) :
    (shiftForm h F).value = fun σ x => F.value σ (x + h) := by
  funext σ x
  show (List.map (fun b => b.scalar * b.test (Parisi.Spatial.move σ x))
      (List.map (shiftAtom h) F.atoms)).sum
    = (List.map (fun a => a.scalar * a.test (Parisi.Spatial.move σ (x + h))) F.atoms).sum
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a _ => atom_term h σ x a)

private theorem shiftForm_mass (h : Parisi.Torus d L) (F : Parisi.Spatial.Form d L) :
    (shiftForm h F).mass = F.mass := by
  show (List.map (fun b => |b.scalar|) (List.map (shiftAtom h) F.atoms)).sum
    = (List.map (fun a => |a.scalar|) F.atoms).sum
  rw [List.map_map]
  rfl

private theorem radius_shift
    (hTri : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist x z ≤ Parisi.torusDist x y + Parisi.torusDist y z)
    (hTrans : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y)
    (h z : Parisi.Torus d L) (R : ℕ) (hz : Parisi.Spatial.radius z ≤ R) :
    Parisi.Spatial.radius (h + z) ≤ R + Parisi.Spatial.radius h := by
  have ht1 := hTri 0 h (h + z)
  have ht2 : Parisi.torusDist h (h + z) = Parisi.torusDist 0 z := by
    have := hTrans 0 z h
    rw [zero_add, add_comm z h] at this
    exact this
  unfold Parisi.Spatial.radius at hz ⊢
  rw [ht2] at ht1
  omega

private theorem shiftForm_valid
    (hTri : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist x z ≤ Parisi.torusDist x y + Parisi.torusDist y z)
    (hTrans : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y)
    (h : Parisi.Torus d L) (F : Parisi.Spatial.Form d L) (n R : ℕ)
    (hF : F.Valid n R) : (shiftForm h F).Valid n (R + Parisi.Spatial.radius h) := by
  unfold Parisi.Spatial.Form.Valid at hF ⊢
  intro a ha
  have ha' : a ∈ List.map (shiftAtom h) F.atoms := ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨hU, hA, hc, hr⟩ := hF b hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ
    exact hU (Parisi.Spatial.move σ h)
  · intro σ τ hst
    apply hA (Parisi.Spatial.move σ h) (Parisi.Spatial.move τ h)
    intro i hi x hx
    exact hst i hi (h + x) (Finset.mem_image_of_mem (fun z => h + z) hx)
  · exact (Finset.card_image_le).trans hc
  · intro x hx
    have hx' : x ∈ Finset.image (fun z => h + z) b.offsets := hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx'
    exact radius_shift hTri hTrans h z R (hr z hz)

private theorem geometry_facts (hG : Parisi.Contracts.GeometryStatement) (d : Parisi.Dim)
    (L : Parisi.Side) :
    (∀ x y z : Parisi.Torus d L,
      Parisi.torusDist x z ≤ Parisi.torusDist x y + Parisi.torusDist y z) ∧
    (∀ x y z : Parisi.Torus d L,
      Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y) := by
  unfold Parisi.Contracts.GeometryStatement at hG
  obtain ⟨_, _, hL⟩ := hG d
  obtain ⟨hGD, _, _, _, htrans, _, _, _⟩ := hL L
  obtain ⟨_, _, htri, _⟩ := hGD
  exact ⟨htri, htrans⟩

public theorem TayFormMove : Parisi.TayFormMoveStatement := by
  unfold Parisi.TayFormMoveStatement
  intro hG d L n v R c f h ht
  obtain ⟨hTri, hTrans⟩ := geometry_facts hG d L
  unfold Parisi.tayRep at ht ⊢
  obtain ⟨F, hV, hW, hM, hF⟩ := ht
  refine ⟨shiftForm h F, shiftForm_valid hTri hTrans h F n R hV, hW, ?_, ?_⟩
  · rw [shiftForm_mass]
    exact hM
  · rw [shiftForm_value, hF]

end Parisi.TaylorExpansion.Proofs
