import Erdos917.ProfileTouch

/-!
# Paths of length three give many available columns
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

/-- The number of paths y, w, u, z with u in B and w in C exceeds
the allowance for lost neighbors at both ends. -/
def Numerous (G : SimpleGraph V) (B C : Finset V) (r : ℕ) (y z : V) : Prop :=
  ((B.card:ℝ)+C.card)*r < between G (hits G B z) (hits G C y)

/-- A contact for which this path condition holds with every opposite point. -/
def Popular (G : SimpleGraph V) (B C : Finset V) (r : ℕ) (y : V) : Prop :=
  ∀ z ∈ C, Numerous G B C r y z

theorem Numerous.swap (e : Numerous G B C r y z) : Numerous G C B r z y := by
  unfold Numerous
  rw [between_swap,add_comm]
  exact e

theorem Numerous.many (e : Numerous G B C r y z) :
    r < ((hits G B z).filter (fun b => Linked G C r b y)).card := by
  let D := hits G B z
  let T := D.filter (fun b => Linked G C r b y)
  by_contra! few
  have h (b : V) (_ : b ∈ D) :
      ((hits G (hits G C y) b).card:ℝ) ≤ r + if Linked G C r b y then (C.card:ℝ) else 0 := by
    split
    · have sub : hits G (hits G C y) b ⊆ C := hits_sub.trans hits_sub
      exact le_trans (Nat.cast_le.mpr (card_le_card sub))
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · next bad =>
      rw [add_zero,hits_twice,← hits_pair]
      exact Nat.cast_le.mpr (le_of_not_gt bad)
  have hi := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at hi
  change between G D (hits G C y) ≤ (D.card:ℝ)*r+T.card*(C.card:ℝ) at hi
  apply not_le.mpr e
  refine hi.trans ?_
  rw [add_mul,mul_comm (C.card:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right (hits_le G B z) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (Nat.cast_nonneg _))

theorem Ready.sample_col (ok : Ready G A B R r d) (sub : L ⊆ R) (size : L.card ≤ 4)
    (small : d ≤ r*r) (bound : W ⊆ B) (many : r < W.card)
    (sets : V → Finset V)
    (each : ∀ y ∈ W, sets y ⊆ hits G A y ∧ r < (sets y).card) :
    ∃ y ∈ W, ∃ x ∈ sets y, Pass G r L x y := by
  by_contra! empty
  have step (y : V) (m : y ∈ W) : r+1 ≤ tally A (fun x => Fails G r L x y) := by
    obtain ⟨ys,ym⟩ := each y m
    refine le_trans ym (card_le_card ?_)
    intro x h
    obtain ⟨a,b⟩ := hits_iff.mp (ys h)
    exact mem_filter.mpr ⟨a,b,empty y m x h⟩
  have e := (sum_le_sum step).trans ((sum_le_sum_of_subset bound).trans
    ((ok.columns sub size).trans small))
  rw [sum_const,smul_eq_mul] at e
  have low : (r+1)*(r+1) ≤ r*r := (Nat.mul_le_mul_right (r+1) many).trans e
  nlinarith only [low]

theorem Probe.no_linked_test (s : Probe G A B C O R q β r d)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p)
    (um : u ∈ hits G B z) (link : Linked G C r u y)
    (xp : x ∈ hits G A p) (xy : x ∈ hits G A y)
    (test : Pass G r {p,y,z,z} x u) : False := by
  obtain ⟨f,col,good⟩ := test
  obtain ⟨ub,uz⟩ := hits_iff.mp um
  obtain ⟨zc,zp⟩ := hits_iff.mp zm
  have c := s.parts.in_view s.crit (hits_sub xp) ub col
  have ez := c.center_color s.parts ub zc uz.symm (good z (by simp))
  have ep := c.fixed_one ez zp.symm (hits_iff.mp xp).2.symm (good p (by simp))
  have ey := c.contact_color ep (hits_iff.mp ym).2 (hits_iff.mp xy).2.symm (good y (by simp))
  exact c.avoids_linked link ey

end Erdos917.Profile
