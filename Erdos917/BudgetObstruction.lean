import Erdos917.BudgetAugment
import Erdos917.BudgetPool

/-!
# Equivalence between the matching bound and an explicit Hall obstruction
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}

variable [Fintype V]

theorem supply_of_set (stable : MaxStable G A U) (miss : ∀ z ∈ A, ¬G.Adj a z)
    (floor : (A \ U).card ≤ i) (sub : S ⊆ U)
    (count : i + (neighbors G (pool G a A U d r i) S).card ≤ S.card + (A \ U).card) :
    CoverSupply G a A U S (neighbors G (pool G a A U d r i) S) d r i := by
  refine ⟨miss,stable,sub,floor,count,?_⟩
  rintro p ap ⟨x,hx,xp⟩ test
  refine neighbors_iff.mpr ⟨pool_iff.mpr ?_,x,hx,xp⟩
  by_cases m : p ∈ A
  · exact .inl (mem_sdiff.mpr ⟨m,fun u => stable.ind _ (sub hx) _ u xp⟩)
  have ne : p ≠ a := fun eq => miss x (stable.sub (sub hx)) (eq ▸ xp.symm)
  exact .inr ⟨m,ne,ap,test.resolve_left m⟩

theorem Admissible.supply (h : Admissible G a A U d r i) (stable : MaxStable G A U)
    (miss : ∀ z ∈ A, ¬G.Adj a z) :
    ∃ S P, CoverSupply G a A U S P d r i := by
  have fail : ¬ Demand G (pool G a A U d r i) U (A.card-i+1) := by
    intro demand
    obtain ⟨X,sub,eq,f,pair⟩ := Demand.iff_exists.mp demand
    have b := h.limit _ sub _ pair
    omega
  unfold Demand at fail
  push Not at fail
  obtain ⟨S,su,large⟩ := fail
  have cap := h.le
  have key := card_sdiff_add_card_eq_card stable.sub
  exact ⟨S,_,supply_of_set stable miss h.floor su (by omega)⟩

theorem admissible_iff (stable : MaxStable G A U) (miss : ∀ z ∈ A, ¬G.Adj a z) :
    Admissible G a A U d r i ↔ ∃ S P, CoverSupply G a A U S P d r i :=
  ⟨fun h => h.supply stable miss,by rintro ⟨S,P,z⟩; exact z.admissible⟩

structure Largest (G : SimpleGraph V) (a : V) (A U : Finset V) (d r i : ℕ) : Prop
    extends Admissible G a A U d r i where
  best : ∀ t, Admissible G a A U d r t → t ≤ i

theorem largest_exists (G : SimpleGraph V) (a : V) (d r : ℕ) (sub : U ⊆ A) :
    ∃ i, Largest G a A U d r i := by
  let E := (range (A.card+1)).filter (Admissible G a A U d r)
  have put (x) (h : Admissible G a A U d r x) : x ∈ E :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.le),h⟩
  obtain ⟨i,h,best⟩ := E.exists_max_image id ⟨_,put _ (at_floor G a d r sub)⟩
  exact ⟨i,(mem_filter.mp h).2,fun t h => best t (put _ h)⟩

theorem Largest.fail (h : Largest G a A U d r i) :
    ¬Admissible G a A U d r (i+1) := fun e => (Nat.not_succ_le_self i) (h.best _ e)

theorem Largest.demand (h : Largest G a A U d r i) :
    Demand G (pool G a A U d r (i+1)) U (A.card-i) := by
  by_contra bad
  apply h.fail
  refine ⟨Nat.le_succ_of_le h.floor,?_⟩
  intro X sub f pair
  by_contra! over
  exact bad (pair.demand sub (by omega))

end Erdos917.Budget
