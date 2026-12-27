import Erdos917.OutsideEdges

/-!
# Paying for discarded vertices before counting a rectangle
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {X Y A D S T : Finset V} {a : V} {t : ℕ}

theorem count_subgraph (le : F ≤ G) (X Y : Finset V) :
    count X Y F.Adj ≤ count X Y G.Adj := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases h : F.Adj x y
  · simp [h,le h]
  simp only [if_neg h]
  split <;> norm_num

theorem count_restrict [Fintype V] (G : SimpleGraph V) (Y : Finset V)
    (s : A ⊆ X) (size : (X \ A).card ≤ t) :
    count X Y G.Adj ≤ count A Y G.Adj + t*(Fintype.card V:ℝ) := by
  rw [count_degree,count_degree,← sum_sdiff s]
  have le (x : V) (_ : x ∈ X \ A) : deg G Y x ≤ Fintype.card V :=
    le_trans (deg_le G Y x) (Nat.cast_le.mpr (card_le_univ Y))
  have all := sum_le_sum le
  rw [sum_const,nsmul_eq_mul] at all
  rw [add_comm]
  exact add_le_add le_rfl (all.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
    (Nat.cast_nonneg _)))

theorem two_restrictions [Fintype V] (le : F ≤ G)
    (s : A ⊆ X) (h : D ⊆ Y) (size : (X \ A).card ≤ t) (sz : (Y \ D).card ≤ t) :
    count X Y F.Adj ≤ count A D G.Adj + 2*t*(Fintype.card V:ℝ) := by
  have l := count_restrict G Y s size
  have r := count_restrict G A h sz
  rw [count_symm G Y,count_symm G D] at r
  linarith only [count_subgraph le X Y,l,r]

theorem inter_loss (s : X ⊆ S) (few : (S \ T).card ≤ t) (a : V) :
    (X \ ((X ∩ T).erase a)).card ≤ t+1 := by
  have sub : X \ ((X ∩ T).erase a) ⊆ insert a (S \ T) := by
    intro x hx
    obtain ⟨mem,no⟩ := mem_sdiff.mp hx
    by_cases h : x = a
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨s mem,fun xt =>
      no (mem_erase.mpr ⟨h,mem_inter.mpr ⟨mem,xt⟩⟩)⟩))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ few))

end Erdos917.Avoiding
