import Erdos917.BudgetRank

/-!
# The effect of removing one vertex on the degree thresholds
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B S T P Q : Finset V} {d r i j : ℕ}

theorem erase_degree (G : SimpleGraph V) (A : Finset V) (p x : V) :
    degreeOn G A p ≤ degreeOn G (A.erase x) p + 1 := by
  let D := (A.erase x).filter fun z => G.Adj z p
  have sub : (A.filter fun z => G.Adj z p) ⊆ D ∪ {x} := by
    intro z hz
    by_cases e : z = x
    · exact mem_union_right _ (mem_singleton.mpr e)
    obtain ⟨m,adj⟩ := mem_filter.mp hz
    exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨e,m⟩,adj⟩)
  apply (card_le_card sub).trans
  simpa only [D,degreeOn,card_singleton] using card_union_le D {x}

theorem Low.back (rate : d ≤ 2*r) (h : Low G (A.erase x) p d r i) :
    Low G A p d r (i+1) := by
  have t := Nat.mul_le_mul_left d (erase_degree G A p x)
  rw [Nat.mul_add,Nat.mul_one] at t
  unfold Low at h ⊢
  rw [Nat.mul_succ]
  omega

theorem Supply.erase (l : Supply G a A S P d r (i+1)) (rate : d ≤ 2*r) (x : V) :
    Supply G a (A.erase x) (S.erase x) P d r i := by
  refine ⟨?_,?_,?_⟩
  · intro z m
    obtain ⟨ne,h⟩ := mem_erase.mp m
    exact mem_erase.mpr ⟨ne,l.sub h⟩
  · have t := l.count
    by_cases hx : x ∈ S
    · rw [card_erase_of_mem hx]
      omega
    · rw [erase_eq_of_notMem hx]
      omega
  · rintro p ap ⟨z,m,adj⟩ low
    exact l.cover p ap ⟨z,(mem_erase.mp m).2,adj⟩ (low.back rate)

theorem erase_row (G : SimpleGraph V) (B : Finset V) (hx : x ∈ A) :
    holes G (A.erase x) B + lackIn G B x = holes G A B :=
  sum_erase_add _ _ hx

theorem erase_col (G : SimpleGraph V) (A : Finset V) (hy : y ∈ B) :
    holes G A (B.erase y) + lackIn G A y = holes G A B := by
  rw [holes_reverse,erase_row G A hy,holes_reverse]

end Erdos917.Budget
