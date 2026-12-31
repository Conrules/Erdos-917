import Erdos917.ProfileReach

/-!
# The missing pairs forced by a large mixed neighborhood
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d : ℕ} {q θ β δ E : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

/-- The actual errors of the two averaged paths are paid separately.
Here no ordering of B and C is needed. -/
theorem Guard.path_floor (g : Guard G A B C O R q β r d p a)
    (budget : d*(B.card+C.card) ≤ r*r*r) :
    (A.card:ℝ)^2*q + ((hits G B p).card-A.card*q)*((hits G C p).card-A.card*q) ≤
      vacancies G B C + 2*r*((B.card:ℝ)+C.card) := by
  have bc : d*C.card ≤ r*r*r :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left C.card B.card)).trans budget
  have bb : d*B.card ≤ r*r*r :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right B.card C.card)).trans budget
  obtain ⟨y,ym,fy⟩ := g.sparse_start bc
  obtain ⟨z,zm,fz⟩ := g.flip.sparse_start bb
  let X := reach G B (hits G C p)
  let Y := reach G C (hits G B p)
  have lx : hits G B z ⊆ X := reach_hits zm
  have ly : hits G C y ⊆ Y := reach_hits ym
  have x : (A.card:ℝ)*q ≤ (hits G B z).card :=
    (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans (g.parts.flip.BC_degree (hits_sub zm)).le
  have e : (A.card:ℝ)*q ≤ (hits G C y).card :=
    (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans (g.parts.BC_degree (hits_sub ym)).le
  have v : (A.card:ℝ)*q ≤ (hits G B p).card :=
    (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans g.above_B.le
  have w : (A.card:ℝ)*q ≤ (hits G C p).card :=
    (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans g.flip.above_B.le
  have floor := corner_floor (G := G) hits_sub hits_sub g.reach_excludes g.flip.reach_excludes
    lx ly x e v w
    (fun u hu t ht edge => (mem_sdiff.mp ht).2 (reach_iff.mpr
      ⟨(mem_sdiff.mp ht).1,u,hu,edge.symm⟩))
    (fun u hu t ht edge => (mem_sdiff.mp hu).2 (reach_iff.mpr
      ⟨(mem_sdiff.mp (mem_sdiff.mp hu).1).1,t,ht,edge⟩))
  have i : (X.card:ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card reach_sub)
  have j : (Y.card:ℝ) ≤ C.card := Nat.cast_le.mpr (card_le_card reach_sub)
  have eq : (B.card:ℝ)+C.card-2*(A.card*q) = A.card := by
    linarith only [g.parts.side,g.parts.other]
  rw [eq] at floor
  change between G X (hits G C y) ≤ X.card * (2*(r:ℝ)) at fy
  change between G Y (hits G B z) ≤ Y.card * (2*(r:ℝ)) at fz
  rw [between_swap] at fz
  have non : (0:ℝ) ≤ 2*r := by positivity
  change _ ≤ vacancies G B C + between G X (hits G C y) + between G (hits G B z) Y at floor
  linarith only [floor,fy,fz,mul_le_mul_of_nonneg_right i non,mul_le_mul_of_nonneg_right j non]

theorem Guard.path_strict (g : Guard G A B C O R q β r d p a)
    (budget : d*(B.card+C.card) ≤ r*r*r) :
    (A.card:ℝ)^2*q < vacancies G B C + 2*r*((B.card:ℝ)+C.card) := by
  have v : (A.card:ℝ)*q < (hits G B p).card :=
    lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) g.above_B
  have w : (A.card:ℝ)*q < (hits G C p).card :=
    lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) g.flip.above_B
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr v) (sub_pos.mpr w)))
    (g.path_floor budget)

theorem product_correction {a b v w q t : ℝ} (side : b = a*(1+q-t))
    (v0 : v ≤ a*(1-t)) (w0 : w ≤ a*(1-t)) :
    a*(1-t-q)*(v+w-b) ≤ (v-a*q)*(w-a*q) := by
  rw [side]
  linarith only [mul_nonneg (sub_nonneg.mpr v0) (sub_nonneg.mpr w0)]

theorem Guard.path_linear (g : Guard G A B C O R q β r d p a)
    (budget : d*(B.card+C.card) ≤ r*r*r) (half : β ≤ 1-β) :
    (A.card:ℝ)^2*q + A.card*(1-β-q)*
      (((hits G B p).card:ℝ)+(hits G C p).card-B.card) ≤
      vacancies G B C + 2*r*((B.card:ℝ)+C.card) := by
  have v : ((hits G B p).card:ℝ) ≤ A.card*(1-β) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans g.flip.below_C.le
  have w : ((hits G C p).card:ℝ) ≤ A.card*(1-β) :=
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans g.below_C.le).trans
      (mul_le_mul_of_nonneg_left half g.parts.pos.le)
  exact (add_le_add_right (product_correction g.parts.side v w) _).trans (g.path_floor budget)

end Erdos917.Profile
