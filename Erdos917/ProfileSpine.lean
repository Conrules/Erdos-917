import Erdos917.ProfileShoreJoined

/-!
# Selecting a terminal column by distance and number of choices
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

/-- A length witness in the induced graph. -/
def Reaches (G : SimpleGraph V) (T : Finset V) (y b : V) (ℓ : ℕ) :=
  ∃ hy : y ∈ T, ∃ hb : b ∈ T, ∃ a : (G.induce (T : Set V)).Walk ⟨y,hy⟩ ⟨b,hb⟩,
    a.length = ℓ

def Earlier (G : SimpleGraph V) (T : Finset V) (y : V) (ℓ : ℕ) (u : V) :=
  ∃ i < ℓ, Reaches G T y u i

/-- A shortest path ending at a vertex of B. Later we attach one
more edge, choosing its endpoint after the path has been fixed. -/
structure Spine (G : SimpleGraph V) (B C : Finset V) (y b : V)
    (ℓ : ℕ) (w : ℕ → V) : Prop where
  first : w 0 = y
  last : w ℓ = b
  beginB : y ∈ B
  endB : b ∈ B
  inside : ∀ i, w i ∈ B ∪ C
  step : ∀ i < ℓ, G.Adj (w i) (w (i+1))
  shortcut : ∀ u ∈ B ∪ C, ∀ i j, j ≤ ℓ → G.Adj u (w i) → G.Adj u (w j) → j ≤ i+2
  early : ∀ i < ℓ, Earlier G (B ∪ C) y ℓ (w i)
  near : ∀ i, i+1 < ℓ → ∀ u ∈ B, G.Adj u (w i) → Earlier G (B ∪ C) y ℓ u

theorem Reaches.spine (j : Reaches G (B ∪ C) y b ℓ) (yb : y ∈ B) (bb : b ∈ B)
    (least : ¬Earlier G (B ∪ C) y ℓ b) :
    ∃ w, Spine G B C y b ℓ w := by
  obtain ⟨hy,hb,a,rfl⟩ := j
  let H := G.induce (↑(B ∪ C) : Set V)
  refine ⟨fun i => (a.getVert i).val,?_,?_,yb,bb,
    fun i => (a.getVert i).property,fun _ hi => a.adj_getVert_succ hi,?_,?_,?_⟩
  · simp
  · simp
  · intro u hu i t ht hi hj
    have ai : H.Adj (a.getVert i) ⟨u,hu⟩ := hi.symm
    have aj : H.Adj ⟨u,hu⟩ (a.getVert t) := hj
    let e := (a.take i).append (Walk.cons ai (Walk.cons aj (a.drop t)))
    have longer : a.length ≤ e.length :=
      le_of_not_gt fun h => least ⟨_,h,hy,hb,e,rfl⟩
    simp only [e,Walk.length_append,Walk.length_cons,Walk.take_length,Walk.drop_length] at longer
    omega
  · intro i hi
    exact ⟨i,hi,hy,(a.getVert i).property,a.take i,by rw [Walk.take_length,min_eq_left hi.le]⟩
  · intro i hi u ub ui
    have ut := mem_union_left C ub
    have ie : H.Adj (a.getVert i) ⟨u,ut⟩ := ui.symm
    refine ⟨i+1,hi,hy,ut,(a.take i).append (Walk.cons ie Walk.nil),?_⟩
    simp only [Walk.length_append,Walk.length_cons,Walk.length_nil,Walk.take_length]
    omega

/-- The endpoint has many choices, and each strictly earlier B vertex
has a much smaller set of choices. -/
structure Terminal (G : SimpleGraph V) (B C W : Finset V) (y b : V)
    (ℓ r h : ℕ) : Prop where
  many : 2*r < (hits G W b).card
  small : ∀ u ∈ B, Earlier G (B ∪ C) y ℓ u →
    h*(hits G W u).card < (hits G W b).card

theorem Reaches.descend (path : Reaches G (B ∪ C) y b ℓ)
    (yb : y ∈ B) (bb : b ∈ B) (pos : 1 ≤ h)
    (big : 2*r*h^ℓ < (hits G W b).card) :
    ∃ i ≤ ℓ, ∃ u w, Spine G B C y u i w ∧ Terminal G B C W y u i r h := by
  induction ℓ using Nat.strong_induction_on generalizing b with
  | h ℓ ih =>
    by_cases ok : ∀ u ∈ B, Earlier G (B ∪ C) y ℓ u →
        h*(hits G W u).card < (hits G W b).card
    · have least : ¬Earlier G (B ∪ C) y ℓ b := by
        intro e
        exact (ok b bb e).not_ge (Nat.le_mul_of_pos_left _ pos)
      obtain ⟨w,sp⟩ := path.spine yb bb least
      exact ⟨ℓ,le_rfl,b,w,sp,(Nat.le_mul_of_pos_right _ (pow_pos pos ℓ)).trans_lt big,ok⟩
    push Not at ok
    obtain ⟨u,ub,⟨i,il,earlier⟩,gain⟩ := ok
    have large : 2*r*h^i < (hits G W u).card := by
      have m := Nat.mul_le_mul_left (2*r) (Nat.pow_le_pow_right pos il)
      rw [pow_succ,← mul_assoc] at m
      rw [mul_comm h] at gain
      exact lt_of_mul_lt_mul_right ((m.trans_lt big).trans_le gain) (Nat.zero_le h)
    obtain ⟨j,ji,a,w,t⟩ := ih i il earlier ub large
    exact ⟨j,ji.trans il.le,a,w,t⟩

end Erdos917.Profile
