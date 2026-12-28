module
public import Parisi.StarGeometry.Statements.Design

public section
namespace Parisi
open Spatial

theorem sgFootprint_of_parts
    (axisFacts : sgAxisStatement) (refs : sgRefCoordsStatement) (stars : sgStarCoordsStatement)
    (avoid : sgAvoidStatement) (sizes : sgRefsSizeStatement) (edges : sgEdgesStatement)
    (basic : sgPinsBasicStatement) (near : sgNearStatement)
    (sSize : sgStarSizeStatement) (bSize : sgPinsSizeStatement) : sgFootprintStatement := by
  intro g d L m n p q fresh
  let W := sgRefs L p
  let S := sgStar W q
  obtain ⟨one, inj⟩ := axisFacts d L
  obtain ⟨hw, hr⟩ := sizes g d L n p inj fresh.1
  obtain ⟨symmB, h0, hu, _⟩ := basic d L m S
  refine ⟨hw, fun x hx => (hr x hx).1, ?_, ?_, symmB, h0, hu, ?_⟩
  · exact avoid d L m q S W one
      (fun x hx => ⟨(hr x hx).2, refs d L m n p q fresh x hx⟩)
      (fun j x hx => ⟨(stars d L m n p q fresh j x hx).1,
        (stars d L m n p q fresh j x hx).2.1⟩)
  · exact near g d L m S fun j => (edges g d L m n p q j).2.2
  · apply bSize d L m n S
    intro j
    have h := sSize d L m (sgRefs L p) q j
    rw [hw] at h
    exact h

theorem sgBlocks_of_parts
    (axisFacts : sgAxisStatement) (stars : sgStarCoordsStatement) (sep : sgSeparateStatement)
    (cut : sgCutStatement) (edges : sgEdgesStatement) (cover : sgCoverStatement)
    (cross : sgCrossStatement) (basic : sgPinsBasicStatement) : sgBlocksStatement := by
  intro g d L m n p q fresh W S dis T sub
  constructor
  · intro j
    obtain ⟨hmem, hedge, _⟩ := edges g d L m n p q j
    exact ⟨(basic d L m S).2.2.2 j, cut g d L (S j) _ hmem hedge,
      Disjoint.mono_left (sub j) dis, fun x hx => cover g d L m W q j x (sub j hx)⟩
  · intro j l ne
    exact ⟨sep d L m q S (axisFacts d L).1
      (fun i x hx => (stars d L m n p q fresh i x hx).2) j l ne,
      cross g d L m W q j l ne⟩

theorem sgDesign_of_parts (fresh : sgFreshStatement) (fp : sgFootprintStatement)
    (blocks : sgBlocksStatement) : sgDesignStatement := by
  intro g d L m n _ _ h
  obtain ⟨p, q, hq⟩ := fresh d m n h
  have foot := fp g d L m n p q hq
  exact ⟨_, _, _, foot, blocks g d L m n p q hq foot.2.2.1⟩

end Parisi
