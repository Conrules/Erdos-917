import Erdos917.ProfilePoolMass

/-!
# The complementary sets see more than the row allowance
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

/-- Both exceptional sets and their maximality with respect to inclusion. -/
structure Pools (G : SimpleGraph V) (A B C : Finset V) (q θ : ℝ) (P Q : Finset V) : Prop where
  carrier : ∃ l : ℝ, 0 ≤ l ∧ 2*l < A.card*θ ∧ vacancies G B C = l*(A.card*(1-θ)) ∧
    P = firstPool G B C (A.card*q) l ∧ Q = lastPool G B C (A.card*q) l

theorem Parts.pools (s : Parts G A B C O q θ r)
    (few : 2*vacancies G B C < (A.card*(1-θ))*(A.card*θ)) :
    ∃ P Q, Pools G A B C q θ P Q := by
  obtain ⟨l,pos,lo,eq⟩ := s.limit_exists few
  exact ⟨_,_,⟨l,pos,lo,eq,rfl,rfl⟩⟩

theorem Pools.bounds (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r) :
    P ⊆ B ∧ Q ⊆ C ∧ P.card*(A.card*θ) ≤ vacancies G B C ∧
    Q.card*(A.card*(1-θ)) ≤ vacancies G B C ∧
    P.card*(A.card*θ-(Q.card:ℝ))+Q.card*(A.card*(1-θ)-(P.card:ℝ)) ≤ vacancies G B C := by
  obtain ⟨l,pos,low,eq,rfl,rfl⟩ := h.carrier
  have e := pooled G B C (A.card*q) l
  have m := e.mass s pos low eq
  exact ⟨e.left,e.right,m.2,(mul_le_mul_of_nonneg_right m.1 s.gap_pos.le).trans eq.ge,e.bounds s⟩

theorem Pools.B_hits (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (yb : y ∈ B \ P) : A.card*q < ((hits G (C \ Q) y).card:ℝ) := by
  obtain ⟨l,pos,low,eq,rfl,rfl⟩ := h.carrier
  have e := pooled G B C (A.card*q) l
  obtain ⟨ym,ex⟩ := mem_sdiff.mp yb
  by_contra! no
  exact ex ((e.add_left ym no (e.mass s pos low eq).1).first (mem_insert_self _ _))

theorem Pools.C_hits (h : Pools G A B C q θ P Q)
    (zc : z ∈ C \ Q) : A.card*q < ((hits G (B \ P) z).card:ℝ) := by
  obtain ⟨l,_,_,_,rfl,rfl⟩ := h.carrier
  have e := pooled G B C (A.card*q) l
  obtain ⟨zm,ex⟩ := mem_sdiff.mp zc
  by_contra! no
  exact ex ((e.add_right zm no).last (mem_insert_self _ _))

theorem Pools.B_misses (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (yp : y ∈ P) : (A.card:ℝ)+r < ((hits G A y).card:ℝ)+Q.card := by
  obtain ⟨l,_,_,_,rfl,rfl⟩ := h.carrier
  have e := pooled G B C (A.card*q) l
  linarith only [s.deg_B (e.left yp),hits_restore G (lastPool G B C (A.card*q) l) C y,
    e.toC y yp]

theorem Pools.C_misses (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (zq : z ∈ Q) : (A.card:ℝ)+r < ((hits G A z).card:ℝ)+P.card := by
  obtain ⟨l,_,_,_,rfl,rfl⟩ := h.carrier
  have e := pooled G B C (A.card*q) l
  linarith only [s.flip.deg_B (e.right zq),hits_restore G (firstPool G B C (A.card*q) l) B z,
    e.toB z zq]

end Erdos917.Profile
