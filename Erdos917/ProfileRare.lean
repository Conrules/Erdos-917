import Erdos917.ProfileColors
import Erdos917.PinCount

/-!
# Exceptional pairs and rare colors in a specified deletion coloring
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {k : ℕ}

variable [Fintype V]

theorem light_of_regular (crit : EdgeCritical G 5) (xy : G.Adj x y)
    (h : ProperOff G x y f) (ok : ¬ Exceptional G G.Adj k x y) :
    (heavy G x f k).card ≤ 2 := by
  by_contra! large
  refine ok ⟨xy,f,h,large,?_⟩
  intro d ne
  obtain ⟨p,ap,cp⟩ := h.blocker crit.obstructed d
  refine ⟨p,ap,?_,cp⟩
  rintro rfl
  exact ne (cp.symm.trans (h.conflict crit.obstructed).symm)

theorem few_other (h : ProperOff G x y f) (bound : 5*k+1 ≤ r) (T : Finset V) :
    ((near G T x).filter fun u => f u.val ∉ heavy G x f k).card ≤ r := by
  let L := univ.filter fun a => (shade G x f a).card < k
  let rare := L.biUnion (shade G x f)
  have size : rare.card ≤ 5 * k := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _a ∈ L, k := sum_le_sum fun _ ha => (mem_filter.mp ha).2.le
      _ = L.card * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right k (by simpa using card_le_univ L)
  apply le_trans _ ((card_insert_le y rare).trans ((Nat.add_le_add_right size 1).trans bound))
  apply card_le_card_of_injOn (fun u : T => u.val)
  · intro u hu
    obtain ⟨near',bad⟩ := mem_filter.mp hu
    have xu := near_iff.mp near'
    by_cases uy : u.val = y
    · exact mem_insert.mpr (.inl uy)
    have ne := h.validAt ⟨xu.ne,uy⟩ xu
    have small : (shade G x f (f u.val)).card < k := by
      by_contra! large
      exact bad (mem_filter.mpr ⟨mem_univ _,ne,large⟩)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨f u.val,mem_filter.mpr ⟨mem_univ _,small⟩,
      mem_filter.mpr ⟨mem_univ _,xu.symm,rfl⟩⟩)
  · exact fun _ _ _ _ eq => Subtype.ext eq

theorem matching_exceptions (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    {δ : ℝ} (hd : 0 < δ) (hk : δ * Fintype.card V ≤ k)
    (hb : 30*(μ:ℝ) ≤ δ ^ 4 * Fintype.card V) :
    ((exceptions G G.Adj k).card : ℝ) ≤ δ * Fintype.card V ^ 2 := by
  apply fewExceptions (b := Fintype.card V * (30*μ)) crit _ hd hk
  · push_cast
    rw [sq]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card V))]
  · intro S priv
    apply Nat.mul_le_mul_left
    exact low.privateBound crit.colorable (fun x => x) (fun x => x) S priv

end Erdos917.Profile
