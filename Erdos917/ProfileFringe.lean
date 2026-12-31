import Erdos917.ProfileSideCost

/-!
# Taking the union of all pairs with small degrees into the complements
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

/-- The first exceptional set is required to have small total
degree into the opposite part. -/
structure Fringe (G : SimpleGraph V) (B C : Finset V) (τ l : ℝ) (P Q : Finset V) : Prop where
  left : P ⊆ B
  right : Q ⊆ C
  seed : SparseTo G P C (τ+l)
  toC : SparseTo G P (C \ Q) τ
  toB : SparseTo G Q (B \ P) τ

noncomputable def firstPool (G : SimpleGraph V) (B C : Finset V) (τ l : ℝ) :=
  B.filter fun y => ∃ P Q, Fringe G B C τ l P Q ∧ y ∈ P

noncomputable def lastPool (G : SimpleGraph V) (B C : Finset V) (τ l : ℝ) :=
  C.filter fun z => ∃ P Q, Fringe G B C τ l P Q ∧ z ∈ Q

theorem Fringe.first (e : Fringe G B C τ l P Q) : P ⊆ firstPool G B C τ l :=
  fun _ m => mem_filter.mpr ⟨e.left m,P,Q,e,m⟩

theorem Fringe.last (e : Fringe G B C τ l P Q) : Q ⊆ lastPool G B C τ l :=
  fun _ m => mem_filter.mpr ⟨e.right m,P,Q,e,m⟩

theorem pooled (G : SimpleGraph V) (B C : Finset V) (τ l : ℝ) :
    Fringe G B C τ l (firstPool G B C τ l) (lastPool G B C τ l) := by
  refine ⟨filter_subset _ _,filter_subset _ _,?_,?_,?_⟩
  · intro y ym
    obtain ⟨P,Q,ok,yp⟩ := (mem_filter.mp ym).2
    exact ok.seed y yp
  · intro y ym
    obtain ⟨P,Q,ok,yp⟩ := (mem_filter.mp ym).2
    exact ok.toC.shrink (sdiff_subset_sdiff (Subset.refl _) ok.last) y yp
  · intro z zm
    obtain ⟨P,Q,ok,zq⟩ := (mem_filter.mp zm).2
    exact ok.toB.shrink (sdiff_subset_sdiff (Subset.refl _) ok.first) z zq

theorem Fringe.add_left (e : Fringe G B C τ l P Q) (yb : y ∈ B)
    (low : ((hits G (C \ Q) y).card:ℝ) ≤ τ) (cap : (Q.card:ℝ) ≤ l) :
    Fringe G B C τ l (insert y P) Q := by
  refine ⟨insert_subset yb e.left,e.right,e.seed.enlarge ?_,e.toC.enlarge low,
    e.toB.shrink (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))⟩
  exact (hits_restore G Q C y).trans (add_le_add low cap)

theorem Fringe.add_right (e : Fringe G B C τ l P Q) (zc : z ∈ C)
    (low : ((hits G (B \ P) z).card:ℝ) ≤ τ) : Fringe G B C τ l P (insert z Q) :=
  ⟨e.left,insert_subset zc e.right,e.seed,
    e.toC.shrink (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)),e.toB.enlarge low⟩

end Erdos917.Profile
