import Erdos917.Cover

/-!
# A witness of high degree forces a unique contact across a bridge
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B S T P Q : Finset V} {d r i j : ℕ}

noncomputable def degreeOn (G : SimpleGraph V) (A : Finset V) (p : V) :=
  (A.filter fun u => G.Adj u p).card

/-- The allowed degree is 2i - 1 at full rate d = r = 1. -/
def Low (G : SimpleGraph V) (A : Finset V) (p : V) (d r i : ℕ) : Prop :=
  d * degreeOn G A p + 2 ≤ 2 * r * i + d

def Light (G : SimpleGraph V) (A B : Finset V) (d r i : ℕ) : Prop :=
  ∀ y ∈ B, d * lackIn G A y < r * i

/-- The specified edge belongs to no four-cycle in the two traces. -/
def Guard (G : SimpleGraph V) (A B : Finset V) (p q x y : V) : Prop :=
  ∀ u ∈ A, G.Adj u p → u ≠ x → ∀ v ∈ B, G.Adj v q → v ≠ y →
    G.Adj u y → G.Adj x v → ¬G.Adj u v

theorem Guard.swap (h : Guard G A B p q x y) : Guard G B A q p y x := by
  intro v hv ev nv u hu eu nu vy xu vu
  exact h u hu eu nu v hv ev nv xu.symm vy.symm vu.symm

theorem degree_le {u v : V} (cut : ∀ z ∈ A, G.Adj z p → z ≠ x →
    G.Adj z u → ¬G.Adj z v) :
    degreeOn G A p ≤ lackIn G A u + lackIn G A v + 1 := by
  let L := A.filter (fun z => ¬G.Adj u z)
  let R := A.filter (fun z => ¬G.Adj v z)
  have sub : (A.filter fun z => G.Adj z p) ⊆ (L ∪ R) ∪ {x} := by
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    by_cases eq : z = x
    · exact mem_union_right _ (mem_singleton.mpr eq)
    apply mem_union_left
    by_cases a : G.Adj u z
    · exact mem_union_right _ (mem_filter.mpr ⟨m,fun b => cut z m e eq a.symm b.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨m,a⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [card_singleton]
  exact Nat.add_le_add_right (card_union_le L R) 1

theorem Guard.only (g : Guard G A B p q x y) (light : Light G A B d r i)
    (hy : y ∈ B) (high : ¬ Low G A p d r i) :
    ∀ v ∈ B, G.Adj v q → v ≠ y → ¬G.Adj x v := by
  intro v hv ev nv xv
  apply high
  have k := degree_le (G := G) (p := p) (A := A) (x := x) (u := y) (v := v)
    (fun u m e ne uy => g u m e ne v hv ev nv uy xv)
  have t := Nat.mul_le_mul_left d k
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at t
  unfold Low
  linarith only [t,light y hy,light v hv]

theorem only_low (light : Light G B A d r j) (hx : x ∈ A)
    (only : ∀ v ∈ B, G.Adj v q → v ≠ y → ¬G.Adj x v) :
    Low G B q d r j := by
  have k := degree_le (G := G) (p := q) (A := B) (x := y) (u := x) (v := x)
    (fun v m e ne vx => (only v m e ne vx.symm).elim)
  have t := Nat.mul_le_mul_left d k
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at t
  unfold Low
  linarith only [t,light x hx]

end Erdos917.Budget
