import Mathlib.Combinatorics.SimpleGraph.Metric
import Erdos917.ProfileBroad

/-!
# Shortest paths across the two smaller parts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

/-- Reachability with both endpoints and the entire walk in T. -/
def Joined (G : SimpleGraph V) (T : Finset V) (y z : V) :=
  ∃ hy : y ∈ T, ∃ hz : z ∈ T,
    (G.induce (T : Set V)).Reachable ⟨y,hy⟩ ⟨z,hz⟩

/-- The path is indexed by its vertices, from zero through ℓ. Only the
two-step shortcut inequality is needed from minimality. -/
structure ShorePath (G : SimpleGraph V) (B C : Finset V) (y z : V)
    (ℓ : ℕ) (w : ℕ → V) : Prop where
  first : w 0 = y
  last : w ℓ = z
  beginB : y ∈ B
  endC : z ∈ C
  inside : ∀ i, w i ∈ B ∪ C
  step : ∀ i < ℓ, G.Adj (w i) (w (i+1))
  shortcut : ∀ u ∈ B ∪ C, ∀ i j, j ≤ ℓ → G.Adj u (w i) → G.Adj u (w j) → j ≤ i+2

theorem Joined.shortest (j : Joined G (B ∪ C) y z) (yb : y ∈ B) (zc : z ∈ C) :
    ∃ ℓ w, ShorePath G B C y z ℓ w := by
  obtain ⟨hy,hz,reach⟩ := j
  obtain ⟨a,len⟩ := reach.exists_walk_length_eq_dist
  refine ⟨a.length,fun i => (a.getVert i).val,?_,?_,yb,zc,
    fun i => (a.getVert i).property,fun _ hi => a.adj_getVert_succ hi,?_⟩
  · simp
  · simp
  intro u hu i t ht hi hj
  let H := G.induce (↑(B ∪ C) : Set V)
  have ai : H.Adj (a.getVert i) ⟨u,hu⟩ := hi.symm
  have aj : H.Adj ⟨u,hu⟩ (a.getVert t) := hj
  have shorter := SimpleGraph.dist_le ((a.take i).append (Walk.cons ai (Walk.cons aj (a.drop t))))
  rw [← len] at shorter
  simp only [Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length] at shorter
  omega

theorem ShorePath.shore (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r) (hi : i ≤ ℓ) :
    (i%2 = 0 ∧ w i ∈ B) ∨ (i%2 = 1 ∧ w i ∈ C) := by
  induction i with
  | zero => exact .inl ⟨rfl, a.first.symm ▸ a.beginB⟩
  | succ i ih =>
    have e := a.step i hi
    rcases ih (by omega) with ⟨hi',hb⟩|⟨hi',hc⟩
    · exact .inr ⟨by omega,(mem_union.mp (a.inside (i+1))).resolve_left
        (fun h => s.middle _ hb _ h e)⟩
    · exact .inl ⟨by omega,(mem_union.mp (a.inside (i+1))).resolve_right
        (fun h => s.right _ hc _ h e)⟩

theorem ShorePath.odd (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r) : ℓ%2 = 1 := by
  rcases a.shore s (le_refl ℓ) with ⟨_,h⟩|⟨h,_⟩
  · rw [a.last] at h
    exact (disjoint_left.mp s.shore_disjoint h a.endC).elim
  · exact h

theorem ShorePath.hit_parity (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r) (ut : u ∈ B ∪ C)
    (hi : i ≤ ℓ) (hu : G.Adj u (w i)) : i%2 = if u ∈ B then 1 else 0 := by
  split_ifs with h
  · exact ((a.shore s hi).resolve_left (fun t => s.middle _ h _ t.2 hu)).1
  · exact ((a.shore s hi).resolve_right
      (fun t => s.right _ ((mem_union.mp ut).resolve_left h) _ t.2 hu)).1

theorem ShorePath.visits (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r) (ut : u ∈ B ∪ C) :
    ((range (ℓ+1)).filter fun i => G.Adj u (w i)).card ≤ 2 := by
  by_contra! many
  obtain ⟨i,im,j,jm,k,km,ij,ik,jk⟩ := two_lt_card.mp many
  simp only [mem_filter,mem_range,Nat.lt_succ_iff] at im jm km
  have gap := a.shortcut u ut
  have := gap i j jm.1 im.2 jm.2
  have := gap i k km.1 im.2 km.2
  have := gap j i im.1 jm.2 im.2
  have := gap j k km.1 jm.2 km.2
  have := gap k i im.1 km.2 im.2
  have := gap k j jm.1 km.2 jm.2
  have := a.hit_parity s ut im.1 im.2
  have := a.hit_parity s ut jm.1 jm.2
  have := a.hit_parity s ut km.1 km.2
  omega

end Erdos917.Profile
