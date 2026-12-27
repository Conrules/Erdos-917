import Erdos917.RootedResistance

/-!
# Two links supporting large matchings after every deletion within budget
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v a y : V}
  {S : Finset V} {m t : ℕ} {w : ℝ}

/-- For each exceptional set B, the matching may depend on B. The designated
side lies in S minus B. No restriction is imposed on the other side. -/
def Persistent (G : SimpleGraph V) (S : Finset V) (t m : ℕ) : Prop :=
  ∀ B : Finset V, B.card ≤ t → ∃ i, m < i ∧ Anchored G (S \ B) i

omit [Fintype V] in
theorem persistent_of_not_fragile (h : ¬ Fragile G S t m) : Persistent G S t m := by
  intro B size
  have trim : Trimmed S (S \ B) t := by
    refine ⟨sdiff_subset,le_trans (card_le_card ?_) size⟩
    intro y hy
    obtain ⟨ys,no⟩ := mem_sdiff.mp hy
    by_contra absent
    exact no (mem_sdiff.mpr ⟨ys,absent⟩)
  by_contra! bad
  exact h ⟨S \ B,trim,fun i p => le_of_not_gt fun gt => bad i gt p⟩

theorem persistent_of_scale (crit : EdgeCritical G 5) (le : F ≤ G) (va : F.Adj v a)
    (big : 12*(m:ℝ)+3 < robust G F t v a) : Persistent G (link F v a) t m :=
  persistent_of_not_fragile fun h => not_le.mpr big (fragile_scale crit le va h)

theorem persistent_pair (crit : EdgeCritical G 5) (le : F ≤ G)
    (va : F.Adj v a) (ay : F.Adj a y) (yv : F.Adj y v)
    (fit : (12*(m:ℝ)+3)^2 ≤ w) (h : Strong G F t w v a y) :
    (Persistent G (link F v a) t m ∧ Persistent G (link F a y) t m) ∨
    (Persistent G (link F a y) t m ∧ Persistent G (link F y v) t m) ∨
    (Persistent G (link F y v) t m ∧ Persistent G (link F v a) t m) := by
  unfold Strong at h
  rw [robust_swap G F t a v,robust_swap G F t y a,robust_swap G F t v y] at h
  have hit {a b : ℝ} (na : 0 ≤ a) (nb : 0 ≤ b) (ab : w < a*b) :
      12*(m:ℝ)+3 < a ∨ 12*(m:ℝ)+3 < b := by
    by_contra! bz
    apply (not_le.mpr ab)
    rw [sq] at fit
    exact le_trans (mul_le_mul bz.1 bz.2 nb (na.trans bz.1)) fit
  have va' := persistent_of_scale (t:=t) (m:=m) crit le va
  have ay' := persistent_of_scale (t:=t) (m:=m) crit le ay
  have yv' := persistent_of_scale (t:=t) (m:=m) crit le yv
  have va0 : 0 ≤ robust G F t v a := (scale_pos _ _).le
  have ay0 : 0 ≤ robust G F t a y := (scale_pos _ _).le
  have yv0 : 0 ≤ robust G F t y v := (scale_pos _ _).le
  rcases hit va0 ay0 h.2.1 with a1 | b1
  · rcases hit ay0 yv0 h.2.2 with b2 | c2
    · exact .inl ⟨va' a1,ay' b2⟩
    exact .inr (.inr ⟨yv' c2,va' a1⟩)
  rcases hit yv0 va0 h.1 with c2 | a2
  · exact .inr (.inl ⟨ay' b1,yv' c2⟩)
  exact .inl ⟨va' a2,ay' b1⟩

end Erdos917.Rooted
