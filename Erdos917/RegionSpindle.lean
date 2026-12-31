import Erdos917.RegionLoad

/-!
# Excluding a spindle whose vertices are pairwise compatible
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {a a' e e' t : V} {g : V → Fin 3}

def Compatible (L : V → V → Prop) (W : Finset V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, L x y

theorem Zone.local_cost (h : Zone G U L r b d) (sub : W ⊆ U)
    (ok : Compatible L W) (size : W.card ≤ 7) :
    tally U (fun t => ¬ Local G W t) ≤ 56*b := by
  have le : tally U (fun t => ¬ Local G W t) ≤ W.card * ((W.card+1)*b) := by
    apply tally_any (R := fun x t => ¬ Works G x t r W)
    · intro t _ bad
      by_contra! no
      exact bad fun x m => Works.local_three (no x m)
    · exact fun x m => h.access x (sub m) W sub (ok x m)
  apply le.trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right b (by nlinarith)

theorem point_load (p : Wing G W x u a a') (q : Wing G W x v e e') (uv : G.Adj u v)
    (t : V) :
    2*touch G x t + touch G u t + touch G v t + touch G a t +
      touch G a' t + touch G e t + touch G e' t ≤
    4 + 4*(if ¬Local G W t then 1 else 0) := by
  split
  · have := touch_le G x t
    have := touch_le G u t
    have := touch_le G v t
    have := touch_le G a t
    have := touch_le G a' t
    have := touch_le G e t
    have := touch_le G e' t
    omega
  · next h => simpa using (not_not.mp h).load p q uv

theorem total_load (p : Wing G W x u a a') (q : Wing G W x v e e') (uv : G.Adj u v)
    (U : Finset V) :
    2*(nbr G U x).card + (nbr G U u).card + (nbr G U v).card + (nbr G U a).card +
      (nbr G U a').card + (nbr G U e).card + (nbr G U e').card ≤
    4*U.card + 4*tally U (fun t => ¬Local G W t) := by
  have h := sum_le_sum (s := U) fun t _ => point_load p q uv t
  have eq : tally U (fun t => ¬Local G W t) =
      ∑ t ∈ U, if ¬ Local G W t then 1 else 0 := by
    unfold tally
    rw [card_filter]
    apply sum_congr rfl
    intro t _
    by_cases ht : Local G W t <;> simp [ht]
  rw [eq]
  simpa only [sum_add_distrib,← mul_sum,touch_sum,sum_const,smul_eq_mul,
    mul_comm U.card 4] using h

theorem Zone.no_spindle (h : Zone G U L r b d) (sub : W ⊆ U)
    (ok : Compatible L W) (size : W.card ≤ 7)
    (p : Wing G W x u a a') (q : Wing G W x v e e') (uv : G.Adj u v) : False := by
  linarith only [h.deep x (sub p.xm),h.deep u (sub p.um),h.deep v (sub q.um),
    h.deep a (sub p.am),h.deep a' (sub p.bm),h.deep e (sub q.am),
    h.deep e' (sub q.bm),h.local_cost sub ok size,h.small,h.positive,total_load p q uv U]

end Erdos917.Region
