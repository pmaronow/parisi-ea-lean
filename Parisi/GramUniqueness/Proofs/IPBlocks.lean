module
public import Parisi.GramUniqueness.Statements.Uniqueness

namespace Parisi.GramUniqueness.Proofs

public theorem IPBlocks : Parisi.GramUniqueness.IPBlocksStatement := by
  unfold Parisi.GramUniqueness.IPBlocksStatement
  intro hm P Q hP hQ hp
  unfold Parisi.GramUniqueness.IPInput at hP hQ
  obtain ⟨gP, sP, uP, dP⟩ := hP
  obtain ⟨gQ, sQ, uQ, dQ⟩ := hQ
  exact OAI.IsingPerceptron.gg_blockLaw_unique hm hm gP gQ sP sQ uP uQ dP dQ hp

end Parisi.GramUniqueness.Proofs
