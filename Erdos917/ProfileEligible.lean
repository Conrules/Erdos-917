import Erdos917.ProfileJointRate
import Erdos917.ProfileSelectedFund

/-!
# Charging a selected contact by itself or with a first-part contact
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

def Eligible (G : SimpleGraph V) (B C : Finset V) (r : ℕ) (U : Finset V) : Prop :=
  U ⊆ B ∧ ∀ y ∈ U, Popular G B C r y

theorem Eligible.sub (s : Eligible G B C r U) (t : W ⊆ U) :
    Eligible G B C r W :=
  ⟨t.trans s.1,fun y hy => s.2 y (t hy)⟩

theorem Eligible.union (s : Eligible G B C r U) (t : Eligible G B C r W) :
    Eligible G B C r (U ∪ W) :=
  ⟨union_subset s.1 t.1,fun y hy => (mem_union.mp hy).elim (s.2 y) (t.2 y)⟩

theorem expense_flip (G : SimpleGraph V) (A B C : Finset V) (q : ℝ) (p : V) :
    expense G A B C q p = expense G A C B q p := by
  unfold expense
  rw [sub_right_comm _ ((hits G B p).card:ℝ) ((hits G C p).card:ℝ)]

theorem expense_bound (G : SimpleGraph V) (A B C : Finset V) (q : ℝ) (p : V) :
    (A.card:ℝ)+A.card*q-(hits G A p).card-(hits G B p).card-(hits G C p).card ≤
      expense G A B C q p := by
  rw [expense,mul_add,mul_one]
  exact le_max_right _ _

theorem Probe.single (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ok : Eligible G B C r U) (cap : (κ:ℝ) ≤ A.card*q) :
    (selected G B U κ p:ℝ) ≤ expense G A B C q p+r := by
  rcases lt_or_ge 0 (selected G B U κ p:ℝ) with high|low
  · obtain ⟨⟨y,ym⟩,cost⟩ := selected_pos high
    have yb := hits_mono ok.1 ym
    have sum : ((hits G A p).card:ℝ)+(hits G C p).card ≤ (A.card:ℝ)+r := by
      rcases (hits G C p).eq_empty_or_nonempty with e|⟨z,zm⟩
      · rw [e,card_empty,Nat.cast_zero]
        linarith only [hits_le G A p,Nat.cast_nonneg (α := ℝ) r]
      exact (s.caps pr yb zm (ok.2 y (hits_sub ym) z (hits_sub zm))).2.1
    linarith only [sum,cost,cap,expense_bound G A B C q p]
  · exact low.trans (add_nonneg (expense_nonneg _ _ _ _ _ _) (Nat.cast_nonneg _))

theorem Probe.first_two (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (ym : y ∈ hits G B p)
    (left : (α:ℝ) ≤ A.card*(1-β)) (right : θ ≤ 1-β)
    (rate : Rate A.card (A.card*q) (A.card*θ) α Ω) :
    (α:ℝ)+A.card*q-(hits G A p).card-(hits G B p).card ≤ Ω*expense G A B C q p+r := by
  apply rate.mixed (Nat.cast_nonneg _) (Nat.cast_nonneg _) (expense_nonneg _ _ _ _ _ _)
    (Nat.cast_nonneg _) (expense_bound G A B C q p)
  intro big
  have e := s.larger pr am ym (by linarith only [big,left])
  constructor
  · linarith only [e.1]
  · linarith only [e.2,s.parts.other,mul_le_mul_of_nonneg_left right s.parts.pos.le]

theorem Probe.mixed (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (sub : U ⊆ B) (cap : (κ:ℝ) ≤ A.card*q)
    (left : (α:ℝ) ≤ A.card*(1-β)) (right : θ ≤ 1-β)
    (rate : Rate A.card (A.card*q) (A.card*θ) α Ω)
    (first : 0 < (contact G A α p:ℝ)) (other : 0 < (selected G B U κ p:ℝ)) :
    (contact G A α p:ℝ) + (selected G B U κ p:ℝ) ≤ Ω*expense G A B C q p+r := by
  obtain ⟨⟨a,am⟩,ca⟩ := contact_pos first
  obtain ⟨⟨y,ym⟩,cb⟩ := selected_pos other
  linarith only [s.first_two pr am (hits_mono sub ym) left right rate,ca,cb,cap]

end Erdos917.Profile
