import Erdos917.ProfileWholeShade
import Erdos917.ProfilePoolDegree

/-!
# Every minority class is contained in the same pair of exceptional sets
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}

theorem Pools.contains (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) (ax : x ∈ A) (yt : y ∈ B ∪ C) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4) (ij : i ≠ j)
    (order : (group B f j).card ≤ (group B f i).card) :
    group B f j ⊆ P ∧ group C f i ⊆ Q := by
  obtain ⟨l,_,lo,eq,rfl,rfl⟩ := h.carrier
  have few : 2*vacancies G B C < (A.card*(1-θ))*(A.card*θ) := by
    rw [eq]
    linarith only [mul_lt_mul_of_pos_right lo s.gap_pos]
  have budget := s.shade_budget crit ax yt c di dj ij
  have sm : ((group C f i).card:ℝ) ≤ l := by
    apply le_of_mul_le_mul_right _ s.gap_pos
    exact (s.minority ax t few order budget).1.trans eq.le
  have yt' : y ∈ C ∪ B := by rw [union_comm]; exact yt
  have right := s.shade_degree crit ax yt c t di
  have left := s.flip.shade_degree crit ax yt' c (tints_exchange t) dj
  have e : Fringe G B C (A.card*q) l (group B f j) (group C f i) := by
    refine ⟨group_sub,group_sub,?_,left,right⟩
    intro v vm
    exact (hits_restore G (group C f i) C v).trans (add_le_add (left v vm) sm)
  exact ⟨e.first,e.last⟩

theorem Pools.dichotomy (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) (ax : x ∈ A) (yt : y ∈ B ∪ C) (c : Dye G x y r f) :
    ((∀ v ∈ B \ P, f v ≠ 2) ∧ ∀ w ∈ C \ Q, f w ≠ 1) ∨
    ((∀ v ∈ B \ P, f v ≠ 1) ∧ ∀ w ∈ C \ Q, f w ≠ 2) := by
  have avoid {U V' : Finset V} {k : Fin 5} (sub : group U f k ⊆ V') :
      ∀ z ∈ U \ V', f z ≠ k := by
    intro z hz e
    exact (mem_sdiff.mp hz).2 (sub (group_eq.mpr ⟨(mem_sdiff.mp hz).1,e⟩))
  rcases le_total (group B f 2).card (group B f 1).card with less|more
  · obtain ⟨a,b⟩ := h.contains s crit ax yt c c.left (by decide) (by decide) (by decide) less
    exact .inl ⟨avoid a,avoid b⟩
  · obtain ⟨a,b⟩ := h.contains s crit ax yt c (tints_exchange c.left)
      (by decide) (by decide) (by decide) more
    exact .inr ⟨avoid a,avoid b⟩

end Erdos917.Profile
