import Erdos917.ColumnAfter
import Erdos917.VariationClusters

/-!
# Supported conflict arcs on both sides of a dense residual table
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows Crossing

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {r m k t : ℕ} {x y p q u : V}
  {L K E δ ε : ℝ}

open Variation

def Cluster (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop) (u : V)
    (K E : ℝ) : Prop :=
  u ∈ Y ∧ ∃ D : Finset (V × V),
    2*(Fintype.card V:ℝ)*K < E*D.card ∧
    ∀ x z, (x,z) ∈ D →
      x ∈ X ∧ z ∈ X ∧ x ≠ z ∧ Bare G X Y P Q x u ∧ Bare G X Y P Q z u ∧
      Single G Y Q x z u ∧ K ≤ E*(returns D x z).card

noncomputable def centers (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop)
    (K E : ℝ) :=
  Y.filter fun u => Cluster G X Y P Q u K E

theorem cluster_of_support {D : Finset (V × V)}
    (hit : Supported (cells G X Y P Q) (collisions G Y Q) u L K E D) (kp : 0 < K) :
    Cluster G X Y P Q u K E := by
  obtain ⟨⟨x,z⟩,e⟩ := hit.nonempty kp
  have mem := (cells_mem (hit.arc e).2.1).2.1
  refine ⟨mem,D,hit.many,?_⟩
  intro a b arc
  obtain ⟨ne,h₁,h₂,clash⟩ := hit.arc arc
  obtain ⟨ha,_,ba⟩ := cells_mem h₁
  obtain ⟨hb,_,bb⟩ := cells_mem h₂
  rw [collisions,if_neg ne] at clash
  exact ⟨ha,hb,ne,ba,bb,(mem_filter.mp clash).2,hit.rich _ _ arc⟩

theorem DenseBare.long (h : DenseBare G X Y P Q t m r δ)
    (hL : 1 ≤ L) (wide : 3 ≤ L*δ) :
    3*(Fintype.card V:ℝ)^2 ≤ L*Draw.length (cells G X Y P Q) := by
  rw [residual_length]
  linarith only [mul_le_mul_of_nonneg_left h.dense.le (zero_le_one.trans hL),
    mul_le_mul_of_nonneg_right wide (sq_nonneg (Fintype.card V:ℝ))]

theorem DenseBare.centers_many (h : DenseBare G X Y P Q t m r δ)
    (n : 0 < Fintype.card V) (hL : 1 ≤ L) (wide : 3 ≤ L*δ)
    (hk : 1 ≤ K) (width : (r:ℝ) ≤ K) (scale : (Fintype.card V:ℝ) ≤ K^2)
    (cap : stage L m K (Fintype.card V)*K ≤ (Fintype.card V:ℝ)) :
    (Fintype.card V:ℝ) <
      L*(centers G X Y P Q K (stage L m K (Fintype.card V))).card := by
  have b := many_columns hL hk (Nat.cast_nonneg m) n scale cap (swap_collision G Y Q)
    (fun x => by simp [collisions]) (fun x z => (clash_limit h.right x z).trans width)
    (fun t ht => private_samples h.left Y (⟨0,ht⟩ : Fin t)) (h.long hL wide)
  refine b.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
    (zero_le_one.trans hL))
  intro u hu
  obtain ⟨_,support⟩ := supports hL hk (swap_collision G Y Q) hu
  have c := cluster_of_support support (zero_lt_one.trans_le hk)
  exact mem_filter.mpr ⟨c.1,c⟩

end Erdos917.ColumnElim
