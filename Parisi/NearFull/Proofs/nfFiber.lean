module
public import Parisi.NearFull.Statements.Cost

namespace Parisi.NearFull.Proofs

private def nfPairOrd {V : Type} {a b : V} (hab : a ≠ b) : Bool → NFOrdered V :=
  fun c => cond c ⟨(a, b), hab⟩ ⟨(b, a), hab.symm⟩

private theorem nfPairOrd_forget {V : Type} {a b : V} (hab : a ≠ b)
    (he : ¬ (Sym2.mk a b).IsDiag) (c : Bool) :
    nfForget (nfPairOrd hab c) = ⟨Sym2.mk a b, he⟩ := by
  cases c
  · exact Subtype.ext Sym2.eq_swap.symm
  · rfl

private theorem nfPair_card (V : Type) [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b)
    (he : ¬ (Sym2.mk a b).IsDiag) :
    Fintype.card {x : NFOrdered V // nfForget x = ⟨Sym2.mk a b, he⟩} = 2 := by
  let g : Bool → {x : NFOrdered V // nfForget x = ⟨Sym2.mk a b, he⟩} :=
    fun c => ⟨nfPairOrd hab c, nfPairOrd_forget hab he c⟩
  have hinj : Function.Injective g := by
    intro c c' h
    cases c <;> cases c'
    · rfl
    · exact False.elim (hab.symm (congrArg
        (fun z : {x : NFOrdered V // nfForget x = ⟨Sym2.mk a b, he⟩} => z.val.val.1) h))
    · exact False.elim (hab (congrArg
        (fun z : {x : NFOrdered V // nfForget x = ⟨Sym2.mk a b, he⟩} => z.val.val.1) h))
    · rfl
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨⟨p, q⟩, _⟩, hz⟩
    have h2 : Sym2.mk p q = Sym2.mk a b := congrArg Subtype.val hz
    rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have hbij : Function.Bijective g := ⟨hinj, hsurj⟩
  exact (Fintype.card_congr (Equiv.ofBijective g hbij)).symm.trans Fintype.card_bool

public theorem nfFiber : Parisi.nfFiberStatement := by
  intro V _ _ d
  obtain ⟨e, he⟩ := d
  revert he
  refine Sym2.ind (f := fun e => ∀ he : ¬ e.IsDiag,
    Fintype.card {x : NFOrdered V // nfForget x = ⟨e, he⟩} = 2) (fun a b => ?_) e
  intro he
  have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.mpr h)
  exact nfPair_card V hab he

end Parisi.NearFull.Proofs
