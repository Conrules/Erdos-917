import Erdos917.ProfileAllCores

/-!
# Testing a fixed contact from either smaller part
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

/-- The hypotheses for a fixed point test, independent of the ordering
of the two smaller parts. -/
structure Probe (G : SimpleGraph V) (A B C O R : Finset V) (q β : ℝ) (r d : ℕ) : Prop where
  parts : Parts G A B C O q β r
  crit : EdgeCritical G 5
  keepA : A ⊆ R
  keepT : B ∪ C ⊆ R
  ready : Ready G A (B ∪ C) R r d
  small : d ≤ r*r
  pos : 0 < r

theorem Tested.probe (s : Tested G A B C O R q θ r d) :
    Probe G A B C O R q θ r d :=
  ⟨s.parts,s.crit,s.keepA,s.keepT,s.ready,s.small,s.pos⟩

theorem Probe.swap (s : Probe G A B C O R q β r d) :
    Probe G A C B O R q (1-β) r d := by
  refine ⟨s.parts.flip,s.crit,s.keepA,?_,?_,s.small,s.pos⟩
  · rw [union_comm]
    exact s.keepT
  · rw [union_comm]
    exact s.ready

theorem Probe.in_B (s : Probe G A B C O R q β r d) (h : y ∈ B) : y ∈ R :=
  s.keepT (mem_union_left _ h)

theorem Probe.test_B (s : Probe G A B C O R q β r d) : Ready G A B R r d :=
  s.ready.restrict subset_union_left

theorem Parts.deg_A (s : Parts G A B C O q β r) (xa : x ∈ A) :
    (B.card:ℝ)+r < ((hits G B x).card:ℝ) + A.card*q := by
  have e := s.row_hits xa
  rw [parts_union s,Nat.cast_add] at e
  linarith only [e,s.side,s.other,hits_le G C x]

theorem Parts.deg_B (s : Parts G A B C O q β r) (yb : y ∈ B) :
    A.card*(1+q)+r < ((hits G A y).card:ℝ)+(hits G C y).card := by
  rw [← near_hits,← near_hits]
  exact s.columns ⟨y,yb⟩

theorem Parts.hit_many (s : Parts G A B C O q β r) (xa : x ∈ A)
    (sub : U ⊆ B) (big : A.card*q < (U.card:ℝ)) : r < (U ∩ hits G B x).card := by
  have h : (r:ℝ) < (U ∩ hits G B x).card := by
    linarith only [s.deg_A xa,big,meet_size (W := hits G B x) sub hits_sub]
  exact_mod_cast h

theorem View.center_color (c : View G A B C r x y f) (s : Parts G A B C O q β r)
    (yb : y ∈ B) (zc : z ∈ C) (zy : G.Adj z y)
    (k : Follows G x y f z) : f z = 2 := by
  have sum : (A.card:ℝ)+r < ((near G A y).card:ℝ)+(near G A z).card := by
    rw [near_hits,near_hits]
    linarith only [s.BA_degree yb,s.flip.BA_degree zc,Nat.cast_nonneg (α := ℝ) r]
  have big : Fintype.card A + r < (near G A y).card+(near G A z).card := by
    rw [Fintype.card_coe]
    exact_mod_cast sum
  obtain ⟨t,tm,_,ok⟩ := shared (R := fun a : A => f a.val ≠ 0) c.first big
  exact (k.2 zy).resolve_left (c.no_other (by rw [c.conflict]; decide)
    (near_iff.mp tm).symm (not_not.mp ok))

theorem View.contact_color (c : View G A B C r x y f) (hp : f p = 1)
    (zp : G.Adj z p) (zx : G.Adj z x) (tz : Follows G x y f z) : f z = 2 :=
  (tz.1 zx).resolve_left (c.no_other (by rw [c.conflict]; decide) zp hp)

end Erdos917.Profile
