import Erdos917.BudgetBlock
import Erdos917.BudgetSingle

/-!
# The observer condition survives removal of a tight matched subset
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

theorem Tight.count (t : Tight G A U f C) (h : CoverMatch G A U f)
    (l : CoverSupply G a A U S P d r i) :
    (i-C.card) + (P \ C).card ≤
      (S \ C.image f).card + ((A \ block C f) \ (U \ C.image f)).card := by
  have sub : S ∩ C.image f ⊆ (P ∩ C).image f := by
    intro z hz
    obtain ⟨m,v⟩ := mem_inter.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp v
    exact mem_image.mpr ⟨p,mem_inter.mpr ⟨l.internal h (t.sub hp) m,hp⟩,rfl⟩
  have sz := (card_le_card sub).trans card_image_le
  have ps := card_sdiff_add_card_inter P C
  have ss := card_sdiff_add_card_inter S (C.image f)
  have r1 := t.remain h
  have r2 := l.count
  have r3 := l.floor
  omega

theorem Tight.trim (t : Tight G A U f C) (h : CoverMatch G A U f)
    (l : CoverSupply G a A U S P d r i) (rate : r ≤ d) :
    CoverSupply G a (A \ block C f) (U \ C.image f) (S \ C.image f) (P \ C)
      d r (i-C.card) := by
  have key := t.remain h
  have cap := l.floor
  have dim : i - C.card + C.card = i := by omega
  refine ⟨fun z m => l.miss z (mem_sdiff.mp m).1,(t.trim_match h).stable,?_,by omega,
    t.count h l,?_⟩
  · intro u hu
    obtain ⟨m,n⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨l.sub m,n⟩
  · rintro p ap ⟨u,m,up⟩ test
    obtain ⟨us,ne⟩ := mem_sdiff.mp m
    refine mem_sdiff.mpr ⟨l.cover p ap ⟨u,us,up⟩ ?_,
      fun z => ne (t.closed p z u (l.sub us) up.symm)⟩
    rcases test with isA|low
    · exact .inl (mem_sdiff.mp isA).1
    have loss := degree_remove G A (block C f) p
    rw [t.size h] at loss
    exact .inr (Low.restore loss (pair_rate rate key dim) low)

end Erdos917.Budget
