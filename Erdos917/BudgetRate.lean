import Erdos917.BudgetCover

/-!
# Changing the degree test after one deletion or several matched deletions
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

theorem Low.restore {h k s : ℕ}
    (loss : degreeOn G A p ≤ degreeOn G S p + s)
    (room : 2*h + d*s ≤ 2*k) (low : Low G S p d 1 h) :
    Low G A p d 1 k := by
  have est := Nat.mul_le_mul_left d loss
  rw [Nat.mul_add] at est
  unfold Low at low ⊢
  rw [Nat.mul_one] at low ⊢
  omega

theorem single_rate {k l : ℕ} (half : d ≤ 2*r) (sub : l ≤ k) :
    2*allowanceAt d r l i + d*1 ≤ 2*allowanceAt d r k (i+1) := by
  have h := Nat.mul_le_mul_left (d-r) sub
  unfold allowanceAt
  rw [Nat.mul_one,Nat.mul_succ]
  omega

theorem pair_rate {k l t : ℕ} (rate : r ≤ d) (key : l + t = k) (dim : j + t = i) :
    2*allowanceAt d r l j + d*(t+t) ≤ 2*allowanceAt d r k i := by
  rw [← key,← dim]
  unfold allowanceAt
  have eq := Nat.add_sub_of_le rate
  have dec : d*t = r*t + (d-r)*t := by rw [← Nat.add_mul,eq]
  rw [Nat.mul_add d,dec]
  exact le_of_eq (by ring)

theorem degree_remove (G : SimpleGraph V) (A C : Finset V) (p : V) :
    degreeOn G A p ≤ degreeOn G (A \ C) p + C.card := by
  let R := (A \ C).filter (fun z => G.Adj z p)
  have sub : (A.filter fun z => G.Adj z p) ⊆ R ∪ C := by
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    by_cases h : z ∈ C
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,h⟩,e⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem card_loss (S : Finset V) (x : V) : S.card ≤ (S.erase x).card + 1 := by
  by_cases h : x ∈ S
  · rw [card_erase_of_mem h]; omega
  · rw [erase_eq_of_notMem h]; omega

end Erdos917.Budget
