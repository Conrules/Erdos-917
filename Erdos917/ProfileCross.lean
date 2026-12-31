import Erdos917.ProfileGeometry

/-!
# Edges between subsets of a pair of parts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q θ β w : ℝ}
  {P Q : Finset (Fin 5)} {k : ℕ} {i j d l : Fin 5}

theorem avoiding_bound {T : Finset B} (h : ∀ u ∈ T, ¬ G.Adj u.val x) :
    T.card + (near G B x).card ≤ B.card := by
  have e : Disjoint T (near G B x) :=
    disjoint_left.mpr fun _ ht hn => h _ ht (near_iff.mp hn)
  have k := card_le_univ (T ∪ near G B x)
  rwa [card_union_of_disjoint e,Fintype.card_coe] at k

theorem Parts.no_cross (p : Parts G A B C O q β r) (c : C) {T : Finset B}
    (h : ∀ u ∈ T, ¬ G.Adj u.val c.val) :
    (T.card:ℝ) < (A.card:ℝ)*(1-β) := by
  have he : (T.card:ℝ) + (near G B c.val).card ≤ B.card := by
    exact_mod_cast avoiding_bound h
  linarith only [p.centers c,p.side,near_upper G A c.val,he,Nat.cast_nonneg (α := ℝ) r]

theorem Parts.join_edge (p : Parts G A B C O q β r) {T : Finset B} {U : Finset C}
    (big : A.card < T.card + U.card) :
    ∃ b ∈ T, ∃ c ∈ U, G.Adj b.val c.val := by
  have tb : (T.card:ℝ) ≤ B.card := by
    exact_mod_cast (card_le_univ T).trans (Fintype.card_coe B).le
  have uc : (U.card:ℝ) ≤ C.card := by
    exact_mod_cast (card_le_univ U).trans (Fintype.card_coe C).le
  have total : (A.card:ℝ) < (T.card:ℝ) + U.card := by exact_mod_cast big
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < T.card by
    have e := mul_le_mul_of_nonneg_left p.far p.pos.le
    have t : 0 < (T.card:ℝ) := by linarith only [e,total,uc,p.other]
    exact_mod_cast t)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < U.card by
    have e := mul_le_mul_of_nonneg_left p.le p.pos.le
    have t : 0 < (U.card:ℝ) := by linarith only [e,total,tb,p.side]
    exact_mod_cast t)
  by_contra! miss
  have m := p.no_cross (T := T) c (fun u hu => miss u hu c hc)
  have n := p.flip.no_cross (T := U) b (fun u hu a => miss b hb u hu a.symm)
  linarith only [total,m,n]

theorem filter_meet {X : Type*} [Fintype X] [DecidableEq X] {S T : Finset X}
    {p : X → Prop} [DecidablePred p]
    (fee : (S.filter fun x => ¬ p x).card ≤ r) :
    S.card + T.card ≤ Fintype.card X + (S.filter p ∩ T).card + r := by
  have h := card_le_univ (S.filter p ∪ T)
  have t := card_union_add_card_inter (S.filter p) T
  have q := card_filter_add_card_filter_not (s := S) p
  omega

end Erdos917.Profile
