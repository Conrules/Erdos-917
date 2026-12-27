import Erdos917.Internal

/-!
# Concentrating vertex weights on a clique

The objective is the weighted number of ordered edges minus twice
a linear vertex cost. Moving mass between nonadjacent vertices
changes this objective by a linear function of the mass moved.
-/

namespace Erdos917.Concentration
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (F : SimpleGraph V) (c : V → ℝ)
    {S : Finset V} {x y : V} {w u : V → ℝ}

noncomputable def row (S : Finset V) (w : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ S, if F.Adj x y then w y else 0

noncomputable def score (S : Finset V) (w : V → ℝ) : ℝ :=
  ∑ x ∈ S, w x * (row F S w x - 2*c x)

theorem row_same (eq : ∀ v ∈ S, w v = u v) (x : V) :
    row F S w x = row F S u x := by
  apply sum_congr rfl
  intro v hv
  rw [eq v hv]

theorem score_same (eq : ∀ v ∈ S, w v = u v) :
    score F c S w = score F c S u := by
  apply sum_congr rfl
  intro v hv
  rw [eq v hv,row_same F eq]

theorem row_add (fresh : x ∉ S) (w : V → ℝ) (y : V) :
    row F (insert x S) w y = (if F.Adj y x then w x else 0) + row F S w y :=
  sum_insert fresh

theorem score_add (fresh : x ∉ S) (w : V → ℝ) :
    score F c (insert x S) w = score F c S w + 2*w x*(row F S w x-c x) := by
  have split (v : V) :
      w v * (row F (insert x S) w v - 2*c v) =
        w v * (row F S w v - 2*c v)+w x*(if F.Adj x v then w v else 0) := by
    rw [row_add F fresh,show F.Adj v x ↔ F.Adj x v from F.adj_comm v x]
    split_ifs <;> ring
  rw [score,sum_insert fresh,row_add F fresh,if_neg (show ¬F.Adj x x from F.irrefl),zero_add]
  simp_rw [split]
  rw [sum_add_distrib,← mul_sum]
  change w x * (row F S w x - 2*c x)+(score F c S w+w x*row F S w x) = _
  ring

theorem merge (fx : x ∉ S) (fy : y ∉ S) (ne : x ≠ y) (no : ¬F.Adj x y)
    (non : ∀ z ∈ insert x (insert y S), 0 ≤ w z)
    (cmp : row F S w y-c y ≤ row F S w x-c x) :
    ∃ v : V → ℝ, (∀ z ∈ insert x S, 0 ≤ v z) ∧
      (∑ z ∈ insert x S, v z) = ∑ z ∈ insert x (insert y S), w z ∧
      score F c (insert x (insert y S)) w ≤ score F c (insert x S) v := by
  let v := Function.update w x (w x+w y)
  have eq (z) (hz : z ∈ S) : v z = w z := by
    have h : z ≠ x := fun e => fx (e ▸ hz)
    exact Function.update_of_ne h _ _
  have ex : v x = w x+w y := Function.update_self _ _ _
  have nx : x ∉ insert y S := by simp [ne,fx]
  have hy := non y (by simp)
  refine ⟨v,?_,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | h
    · rw [ex]
      exact add_nonneg (non _ (by simp)) hy
    rw [eq z h]
    exact non _ (by simp [h])
  · rw [sum_insert fx,sum_insert nx,sum_insert fy,ex,sum_congr rfl eq,add_assoc]
  rw [score_add F c nx,score_add F c fy,score_add F c fx,ex,
    score_same F c eq,row_same F eq,row_add F fy,if_neg no,zero_add]
  linarith only [mul_le_mul_of_nonneg_left cmp hy]

end Erdos917.Concentration