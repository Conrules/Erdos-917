import Erdos917.RegionWing

/-!
# The weight of a point relative to the seven vertices of a spindle
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {a a' e e' t : V} {g : V → Fin 3}

noncomputable def touch (G : SimpleGraph V) (x t : V) : ℕ := if G.Adj x t then 1 else 0

theorem touch_le (G : SimpleGraph V) (x t : V) : touch G x t ≤ 1 := by
  unfold touch
  split <;> omega

theorem touch_yes (h : G.Adj x t) : touch G x t = 1 := if_pos h

theorem touch_no (h : ¬G.Adj x t) : touch G x t = 0 := if_neg h

theorem touch_pos (h : 0 < touch G x t) : G.Adj x t := by
  by_contra ne
  rw [touch_no ne] at h
  omega

theorem pair_hit (h : 0 < touch G a t + touch G a' t) : G.Adj a t ∨ G.Adj a' t := by
  by_cases e : G.Adj a t
  · exact .inl e
  rw [touch_no e,zero_add] at h
  exact .inr (touch_pos h)

theorem touch_sum (G : SimpleGraph V) (U : Finset V) (x : V) :
    (∑ t ∈ U, touch G x t) = (nbr G U x).card := by
  simp only [touch,nbr,card_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : G.Adj x t
  · simp [h,h.symm]
  · have r : ¬ G.Adj t x := fun a => h a.symm
    simp [h,r]

theorem Local.triple (h : Local G W t) (xm : x ∈ W) (am : a ∈ W) (bm : a' ∈ W)
    (xa : G.Adj x a) (xb : G.Adj x a') (ab : G.Adj a a') :
    touch G x t + touch G a t + touch G a' t ≤ 2 := by
  by_contra! bad
  have := touch_le G x t
  have := touch_le G a t
  have := touch_le G a' t
  exact h.no_triangle xm am bm xa xb ab (touch_pos (by omega))
    (touch_pos (by omega)) (touch_pos (by omega))

theorem Local.single (h : Local G W t) (p : Wing G W x u a a')
    (q : Wing G W x v e e') (uv : G.Adj u v) (xt : G.Adj x t)
    (ha : 0 < touch G a t + touch G a' t)
    (he : 0 < touch G e t + touch G e' t) (ut : G.Adj u t) : False := by
  rcases pair_hit ha with h₁|h₁ <;> rcases pair_hit he with h₂|h₂
  · exact h.no_mixed p q uv xt ut h₁ h₂
  · exact h.no_mixed p q.turn uv xt ut h₁ h₂
  · exact h.no_mixed p.turn q uv xt ut h₁ h₂
  · exact h.no_mixed p.turn q.turn uv xt ut h₁ h₂

theorem Local.load (h : Local G W t) (p : Wing G W x u a a')
    (q : Wing G W x v e e') (uv : G.Adj u v) :
    2*touch G x t + touch G u t + touch G v t + touch G a t +
      touch G a' t + touch G e t + touch G e' t ≤ 4 := by
  by_cases xt : G.Adj x t
  · have l := h.triple p.xm p.am p.bm p.xa p.xb p.ab
    have r := h.triple q.xm q.am q.bm q.xa q.xb q.ab
    have hi := touch_yes xt
    have z : touch G u t + touch G v t ≤ 1 := by
      have := touch_le G u t
      have := touch_le G v t
      by_contra! bad
      exact h.no_tips p q uv xt (touch_pos (by omega)) (touch_pos (by omega))
    by_contra! bad
    have ha : 0 < touch G a t + touch G a' t := by omega
    have he : 0 < touch G e t + touch G e' t := by omega
    rcases pair_hit (G := G) (a := u) (a' := v) (t := t) (by omega) with ut|vt
    · exact h.single p q uv xt ha he ut
    · exact h.single q p uv.symm xt he ha vt
  · have l := h.triple p.um p.am p.bm p.ua p.ub p.ab
    have r := h.triple q.um q.am q.bm q.ua q.ub q.ab
    rw [touch_no xt]
    omega

end Erdos917.Region
