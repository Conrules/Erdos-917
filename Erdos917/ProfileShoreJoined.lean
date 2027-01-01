import Erdos917.ProfileTwoBlocks
import Erdos917.ProfilePathSeparation

/-!
# A vacancy criterion for excluding simultaneous contacts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem Joined.self (h : y ∈ T) : Joined G T y y :=
  ⟨h,h,SimpleGraph.Reachable.refl _⟩

theorem Joined.extend (j : Joined G T y z) (zu : G.Adj z u)
    (hu : u ∈ T) : Joined G T y u := by
  obtain ⟨hy,hz,walk⟩ := j
  have adj : (G.induce (T : Set V)).Adj ⟨z,hz⟩ ⟨u,hu⟩ := zu
  exact ⟨hy,hu,walk.trans adj.reachable⟩

/-- When the two smaller parts have few missing pairs, any two
vertices on opposite sides can be joined inside their union. -/
theorem Parts.joined_of_cost (s : Parts G A B C O q β r)
    {h : ℝ} (le : h ≤ r) (small : vacancies G B C ≤ (A.card*q+h)*(A.card-2*h))
    (yb : y ∈ B) (zc : z ∈ C) : Joined G (B ∪ C) y z := by
  by_contra disconnected
  let U := B.filter (Joined G (B ∪ C) y)
  let W := C.filter (Joined G (B ∪ C) y)
  have start : U.Nonempty := ⟨y,mem_filter.mpr ⟨yb,Joined.self (mem_union_left C yb)⟩⟩
  have stop : (C \ W).Nonempty :=
    ⟨z,mem_sdiff.mpr ⟨zc,fun h => disconnected (mem_filter.mp h).2⟩⟩
  apply small.not_gt
  refine s.split_cost le (filter_subset _ _) (filter_subset _ _) start stop ?_ ?_
  · intro u um v vm edge
    obtain ⟨vc,out⟩ := mem_sdiff.mp vm
    exact out (mem_filter.mpr
      ⟨vc,(mem_filter.mp um).2.extend edge (mem_union_right B vc)⟩)
  · intro u um v vm edge
    obtain ⟨ub,out⟩ := mem_sdiff.mp um
    exact out (mem_filter.mpr
      ⟨ub,(mem_filter.mp vm).2.extend edge.symm (mem_union_left C ub)⟩)

theorem Parts.joined (s : Parts G A B C O q β r)
    (small : vacancies G B C ≤ (A.card:ℝ)^2*q) (yb : y ∈ B) (zc : z ∈ C) :
    Joined G (B ∪ C) y z :=
  s.joined_of_cost (Nat.cast_nonneg r) (by linarith only [small]) yb zc

theorem Probe.two_contacts (s : Probe G A B C O R q β r d)
    (ok : WideReady G A (B ∪ C) R r k)
    (budget : 2*((B ∪ C).card:ℝ) ≤ k*(A.card*q))
    (small : vacancies G B C ≤ (A.card:ℝ)^2*q) (pr : p ∈ R)
    (ym : (hits G B p).Nonempty) (zm : (hits G C p).Nonempty) :
    ((hits G A p).card:ℝ) < A.card*(1-q) := by
  obtain ⟨y,yh⟩ := ym
  obtain ⟨z,zh⟩ := zm
  exact lt_of_not_ge fun high => s.separate_contacts ok budget pr high yh zh
    (s.parts.joined small (hits_sub yh) (hits_sub zh))

theorem Probe.single_shore (s : Probe G A B C O R q β r d)
    (ok : WideReady G A (B ∪ C) R r k)
    (budget : 2*((B ∪ C).card:ℝ) ≤ k*(A.card*q))
    (small : vacancies G B C ≤ (A.card:ℝ)^2*q) (pr : p ∈ R)
    (high : A.card*(1-q) ≤ ((hits G A p).card:ℝ)) :
    hits G B p = ∅ ∨ hits G C p = ∅ := by
  by_contra! both
  exact high.not_gt (s.two_contacts ok budget small pr both.1 both.2)

end Erdos917.Profile
