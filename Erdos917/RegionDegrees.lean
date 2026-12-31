import Erdos917.RegionCount

/-!
# Neighborhood sizes inside and across sets of vertices
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

noncomputable def nbr (G : SimpleGraph V) (S : Finset V) (x : V) :=
  S.filter fun v => G.Adj v x

noncomputable def meet (G : SimpleGraph V) (S : Finset V) (x y : V) :=
  nbr G S x ∩ nbr G S y

theorem mem_nbr : z ∈ nbr G S x ↔ z ∈ S ∧ G.Adj z x := mem_filter

theorem mem_meet : z ∈ meet G S x y ↔ z ∈ S ∧ G.Adj z x ∧ G.Adj z y := by
  simp only [meet,mem_inter,mem_nbr]
  tauto

theorem meet_comm (G : SimpleGraph V) (S : Finset V) (x y : V) :
    meet G S x y = meet G S y x := inter_comm _ _

theorem nbr_sub (G : SimpleGraph V) (S : Finset V) (x : V) : nbr G S x ⊆ S :=
  filter_subset _ _

theorem meet_sub (G : SimpleGraph V) (S : Finset V) (x y : V) : meet G S x y ⊆ S :=
  fun _ m => (mem_meet.mp m).1

theorem nbr_le (G : SimpleGraph V) (S : Finset V) (x : V) : (nbr G S x).card ≤ S.card :=
  card_le_card (nbr_sub _ _ _)

theorem nbr_mono (G : SimpleGraph V) (x : V) (sub : S ⊆ T) :
    (nbr G S x).card ≤ (nbr G T x).card :=
  card_le_card fun _ h => mem_nbr.mpr ⟨sub (mem_nbr.mp h).1,(mem_nbr.mp h).2⟩

theorem meet_mono (G : SimpleGraph V) (x y : V) (sub : S ⊆ T) :
    (meet G S x y).card ≤ (meet G T x y).card :=
  card_le_card fun _ h => mem_meet.mpr ⟨sub (mem_meet.mp h).1,(mem_meet.mp h).2⟩

theorem intersect_count (h : A ⊆ S) (g : B ⊆ S) :
    A.card+B.card ≤ S.card+(A ∩ B).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset h g)) _

theorem meet_floor (G : SimpleGraph V) (S : Finset V) (x y : V) :
    (nbr G S x).card + (nbr G S y).card ≤ S.card+(meet G S x y).card :=
  intersect_count (nbr_sub _ _ _) (nbr_sub _ _ _)

theorem trim_nbr (G : SimpleGraph V) (x : V) (h : U ⊆ S) :
    (nbr G S x).card+U.card ≤ S.card+(nbr G U x).card := by
  have e : nbr G S x ∩ U = nbr G U x := by
    ext v
    simp only [mem_inter,mem_nbr]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨h a.1,a.2⟩,a.1⟩⟩
  rw [← e]
  exact intersect_count (nbr_sub _ _ _) h

theorem split_nbr (G : SimpleGraph V) (x : V) (h : U ⊆ A ∪ T) :
    (nbr G U x).card ≤ (nbr G A x).card+(nbr G T x).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z m
  obtain ⟨zu,zx⟩ := mem_nbr.mp m
  rcases mem_union.mp (h zu) with e|e
  · exact mem_union_left _ (mem_nbr.mpr ⟨e,zx⟩)
  · exact mem_union_right _ (mem_nbr.mpr ⟨e,zx⟩)

theorem split_meet (G : SimpleGraph V) (x y : V) (h : U ⊆ A ∪ T) :
    (meet G U x y).card ≤ (meet G A x y).card+(meet G T x y).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z m
  obtain ⟨zu,zx⟩ := mem_meet.mp m
  rcases mem_union.mp (h zu) with e|e
  · exact mem_union_left _ (mem_meet.mpr ⟨e,zx⟩)
  · exact mem_union_right _ (mem_meet.mpr ⟨e,zx⟩)

/-- An additive degree margin in the original graph restricted to S. -/
def Deep (G : SimpleGraph V) (S : Finset V) (d : ℕ) : Prop :=
  ∀ x ∈ S, S.card + 20*d ≤ 2*(nbr G S x).card

theorem Deep.many (h : Deep G S d) (xm : x ∈ S) : 10*d ≤ (nbr G S x).card := by
  have := h x xm
  omega

theorem Deep.common (h : Deep G S d) (xm : x ∈ S) (ym : y ∈ S) :
    20*d ≤ (meet G S x y).card := by
  have := h x xm
  have := h y ym
  have := meet_floor G S x y
  omega

end Erdos917.Region
