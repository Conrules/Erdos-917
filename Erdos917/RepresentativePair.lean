import Erdos917.RepresentativeTangent

/-!
# Representative bounds for both opposite shores

The available quantity is symmetric in the last two anchors, even
though its definition is written in cyclic order.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def Represented (s : Side) (l : Loss) (u p q M B : ℝ) : Prop :=
  let h := s.y-s.m
  let X := h*(h-s.m)-s.available l u p q
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    0 ≤ 4*b*(2*M-a*X)+((a+b)*h-B)^2

structure RepresentativePair (s d r : Side) (l : Loss) (u p q : ℝ) : Prop where
  next : Represented s l u p q p (d.b-d.m)
  prev : Represented s l u p q q (r.b-r.m)

structure RepresentativeSet (t : Data) (x y z : Loss) : Prop where
  first : RepresentativePair t.a t.b t.d x t.u t.ab t.da
  second : RepresentativePair t.b t.d t.a y t.u t.bd t.ab
  third : RepresentativePair t.d t.a t.b z t.u t.da t.bd

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}

theorem representative_pair (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (le : F ≤ G) (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    RepresentativePair (side F a b c m₁ b₁ q₁) (side F b c a m₂ b₂ q₂)
      (side F c a b m₃ b₃ q₃) (losses G F a b c m₁ q₁) (common3 F a b c).card
      (between F a b c) (between F c a b) := by
  constructor
  · rw [shore_swap F b c a] at u₂
    intro x y hx hy
    exact Representative.quadratic u₁ u₂ t crit le hx hy
  intro x y hx hy
  have t' : AnchorTriple F a c b := ⟨t.ac,t.ab,t.bc.symm⟩
  rw [shore_swap F a b c] at u₁
  have rev := Representative.quadratic u₁ u₃ t' crit le hx hy
  have comm : common3 F a c b = common3 F a b c := by
    ext v
    simp only [mem_common3]
    tauto
  dsimp only at rev
  rw [between_flip F a c b,between_flip F b a c,side_swap F a c b,comm] at rev
  simp only [Side.available,Side.demand,losses,reachLoss,reached,comm,shore_swap F a c b,
    add_comm (between F c a b) (between F a b c)] at rev
  exact rev

end Erdos917.Accounts
