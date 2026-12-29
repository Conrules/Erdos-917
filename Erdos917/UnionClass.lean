import Erdos917.UnionTangent

/-!
# Two disjoint classes with different lower prices

Only one class has to be independent. A uniform lower bound on
the sum of the costs along each retained edge suffices.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {U B E : Finset V}
    {p : V → V} {a b P h d r H : ℝ}

theorem pair_union_pay (cap : CenterLimit G F P)
    (sub : E ⊆ U) (dest : ∀ x ∈ E, p x ∈ B) (inj : Set.InjOn p E)
    (edge : ∀ x ∈ E, G.Adj x (p x)) (sep : Disjoint U B)
    (stable : ∀ x ∈ U, ∀ y ∈ U, ¬F.Adj x y)
    (one : ∀ x ∈ U, a ≤ cost F 4 x) (two : ∀ x ∈ B, b ≤ cost F 4 x)
    (ord : b ≤ a) (amt : extraCost F U a+extraCost F B b ≤ H)
    (size : h ≤ (E.card : ℝ))
    (count : d ≤ 0.2*(Fintype.card V+2 : ℝ)+P+U.card+B.card-a-b)
    (price : ∀ x ∈ U ∪ B, ∀ y ∈ U ∪ B, F.Adj x y →
      r+a+b ≤ cost F 4 x+cost F 4 y)
    (big : 0 < h) (pos : 0 < r) :
    ∃ v : ℝ, h*v ≤ H ∧ (d-v)*(r-v) ≤ H := by
  let e := fun z => cost F 4 z - if z ∈ U then a else b
  have eu (x : V) (hx : x ∈ U) : e x = cost F 4 x-a := by simp [e,hx]
  have eb (x : V) (hx : x ∈ B) : e x = cost F 4 x-b := by
    simp [e,Finset.disjoint_right.mp sep hx]
  have non (x : V) (hx : x ∈ U ∪ B) : 0 ≤ e x := by
    rcases mem_union.mp hx with hx | hx
    · rw [eu x hx]; exact sub_nonneg.mpr (one x hx)
    rw [eb x hx]; exact sub_nonneg.mpr (two x hx)
  have sum : (∑ z ∈ U ∪ B, e z) ≤ H := by
    rw [sum_union sep]
    exact (congrArg₂ (· + ·) (sum_congr rfl eu) (sum_congr rfl eb)).le.trans amt
  have low (x : V) (hx : x ∈ U ∪ B) (y : V) (hy : y ∈ U ∪ B)
      (xy : F.Adj x y) : r ≤ e x+e y := by
    have val := price x hx y hy xy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact (stable x hx y hy xy).elim
    · rw [eu x hx,eb y hy]; linarith only [val]
    · rw [eb x hx,eu y hy]; linarith only [val]
    rw [eb x hx,eb y hy]
    linarith only [val,ord]
  have left : E ⊆ U ∪ B := sub.trans subset_union_left
  have right (x : V) (hx : x ∈ E) := mem_union_right U (dest x hx)
  have away : Disjoint E (E.image p) := (sep.mono_left sub).mono_right
    (image_subset_iff.mpr dest)
  refine disjoint_pair_pay (F := F) left right away inj non sum size ?_ ?_ big pos
  · intro x hx
    rw [card_union_of_disjoint sep,Nat.cast_add,eu _ (sub hx),eb _ (dest x hx)]
    linarith only [count,cap _ _ (edge x hx)]
  intro x hx z hz hadj
  rcases hadj with h₁ | h₂
  · linarith only [low _ (left hx) z hz h₁,non _ (right x hx)]
  linarith only [low _ (right x hx) z hz h₂,non _ (left hx)]

end Erdos917
