import Erdos917.RouteGraph

/-!
# The two-star test in either direction of a rectangle
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open SimpleGraph Profile Crossing Rooted EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y S T : Finset V}
  {x y : V} {k t m : ℕ} {δ ε : ℝ}

theorem fee_to_count {k n a b r c e : ℝ}
    (a0 : 0 ≤ a) (an : a ≤ n) (bn : b ≤ n) (rp : 0 ≤ r)
    (kp : 1 ≤ k) (dp : 0 < δ) (big : 2 ≤ k*δ)
    (cost : c ≤ δ/3*n^2) (small : r ≤ δ/3*n)
    (test : k*e ≤ (k+1)*c + k*(a*r) + 2*b*a) : e ≤ 2*δ*n^2 := by
  have k0 : 0 < k := by linarith only [kp]
  have np := a0.trans an
  have le : (k+1)*c ≤ 2*k*(δ/3*n^2) :=
    (mul_le_mul_of_nonneg_left cost (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [kp]) (by positivity))
  have hr := (mul_le_mul_of_nonneg_right an rp).trans
    (mul_le_mul_of_nonneg_left small np)
  have ba := (mul_le_mul_of_nonneg_right bn a0).trans (mul_le_mul_of_nonneg_left an np)
  apply le_of_mul_le_mul_left _ k0
  linarith only [le,ba,test,mul_le_mul_of_nonneg_left hr k0.le,
    mul_le_mul_of_nonneg_right big (sq_nonneg n)]

variable [Fintype V]

theorem Affordable.count (h : Affordable G X Y k (δ/3)) (av : Available G X Y)
    (kp : 1 ≤ k) (dp : 0 < δ) (big : 2 ≤ (k:ℝ)*δ) :
    Avoiding.count X Y G.Adj ≤ 2*δ*(Fintype.card V:ℝ)^2 := by
  obtain ⟨a,t,m,ht,laws,priv,small,cost⟩ := h
  have limit := two_stars laws (available_cuts av) priv k ht
  rw [edge_sum,Fintype.card_coe,Fintype.card_coe] at limit
  exact fee_to_count (Nat.cast_nonneg X.card)
    (by exact_mod_cast card_le_univ X)
    (by exact_mod_cast card_le_univ (actors G Y))
    (Nat.cast_nonneg m) (by exact_mod_cast kp) dp big cost small limit

def EitherWay (G : SimpleGraph V) (X Y : Finset V) (k : ℕ) (d : ℝ) :=
  Affordable G X Y k d ∨ Affordable G Y X k d

theorem EitherWay.count (h : EitherWay G X Y k (δ/3)) (av : Available G X Y)
    (le : F ≤ G) (kp : 1 ≤ k) (dp : 0 < δ) (big : 2 ≤ (k:ℝ)*δ) :
    Avoiding.count X Y F.Adj ≤ 2*δ*(Fintype.card V:ℝ)^2 := by
  refine (Avoiding.count_subgraph le X Y).trans ?_
  rcases h with a|a
  · exact a.count av kp dp big
  rw [Avoiding.count_symm]
  exact a.count av.flip kp dp big


end Erdos917.ColumnElim
