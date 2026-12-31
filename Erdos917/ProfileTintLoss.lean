import Erdos917.ProfileBlocks

/-!
# Sharing the exceptional vertices across both shores
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r k : ℕ} {b : B} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

/-- Exceptional colors on one shore. -/
noncomputable def offPair (G : SimpleGraph V) (B : Finset V) (x : V)
    (f : V → Fin 5) (i j : Fin 5) :=
  B.filter fun z => G.Adj z x ∧ f z ∉ ({i,j} : Finset (Fin 5))

theorem offPair_card (G : SimpleGraph V) (B : Finset V) (x : V)
    (f : V → Fin 5) (i j : Fin 5) :
    (offPair G B x f i j).card =
      ((near G B x).filter fun u => f u.val ∉ ({i,j} : Finset (Fin 5))).card := by
  symm
  apply card_bij (fun u _ => u.val)
  · intro u hu
    obtain ⟨m,n⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨u.property,near_iff.mp m,n⟩
  · intro u _ v _ h
    exact Subtype.ext h
  · intro u hu
    obtain ⟨m,e,n⟩ := mem_filter.mp hu
    exact ⟨⟨u,m⟩,mem_filter.mpr ⟨near_iff.mpr e,n⟩,rfl⟩

theorem Tints.total_loss (t : Tints G x f r {i,j}) (dis : Disjoint B C) :
    ((offPair G B x f i j).card:ℝ) + (offPair G C x f i j).card ≤ r := by
  have h := t.rare (B ∪ C)
  rw [← offPair_card] at h
  have d : Disjoint (offPair G B x f i j) (offPair G C x f i j) :=
    dis.mono (filter_subset _ _) (filter_subset _ _)
  unfold offPair at h d
  rw [filter_union,card_union_of_disjoint d] at h
  unfold offPair
  exact_mod_cast h

theorem shade_count (G : SimpleGraph V) (B : Finset V) (x : V)
    (f : V → Fin 5) (i j : Fin 5) :
    ((near G B x).card:ℝ) ≤ (shade B f i).card + ((shade B f j).card:ℝ) +
      (offPair G B x f i j).card := by
  rw [offPair_card]
  have h := card_filter_add_card_filter_not (s := near G B x)
    (fun z => f z.val ∈ ({i,j} : Finset (Fin 5)))
  have incl : ((near G B x).filter fun z => f z.val ∈ ({i,j} : Finset (Fin 5))) ⊆
      shade B f i ∪ shade B f j := by
    intro u hu
    simpa only [mem_union,shade_iff,mem_insert,mem_singleton] using (mem_filter.mp hu).2
  exact_mod_cast h.ge.trans (Nat.add_le_add_right ((card_le_card incl).trans (card_union_le _ _)) _)

end Erdos917.Profile
