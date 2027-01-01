import Erdos917.ProfileAlternating
import Erdos917.ProfileManyTests

/-!
# At most r rows see all path positions except a prescribed one
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem WideReady.force_C (ok : WideReady G A B R r k)
    (s : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (sub : L ⊆ R) (size : L.card ≤ k) (ax : U ⊆ A) (big : r < U.card)
    (uc : u ∈ C) (ul : u ∈ L) :
    ∃ x ∈ U, ∃ b f, Dye G x b r f ∧ (∀ v ∈ L, Follows G x b f v) ∧ f u = 2 := by
  have mass : A.card*q < ((hits G B u).card:ℝ) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg r)) (s.flip.BC_degree uc)
  obtain ⟨x,xm,b,bm,_,f,col,test⟩ := ok.many_columns s sub size ax big hits_sub mass
  obtain ⟨bb,bu⟩ := hits_iff.mp bm
  exact ⟨x,xm,b,f,col,test,
    (s.in_view crit (ax xm) bb col).center_color s bb uc bu.symm (test _ ul)⟩

theorem WideReady.force_T (ok : WideReady G A (B ∪ C) R r k)
    (s : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (sub : L ⊆ R) (size : L.card ≤ k) (ax : U ⊆ A) (big : r < U.card)
    (ut : u ∈ B ∪ C) (ul : u ∈ L) :
    ∃ x ∈ U, ∃ b f, Dye G x b r f ∧ (∀ v ∈ L, Follows G x b f v) ∧ f u = 2 := by
  rcases mem_union.mp ut with ub|uc
  · exact (ok.restrict subset_union_right).force_C s.flip crit sub size ax big ub ul
  · exact (ok.restrict subset_union_left).force_C s crit sub size ax big uc ul

/-- Rows adjacent to p and to every position other than i.
The status of their edge to position i is unrestricted. -/
noncomputable def exceptRows (G : SimpleGraph V) (A : Finset V) (p : V)
    (ℓ : ℕ) (w : ℕ → V) (i : ℕ) : Finset V :=
  (hits G A p).filter fun x => ∀ j ≤ ℓ, j ≠ i → G.Adj x (w j)

theorem ShorePath.few_rows (a : ShorePath G B C y z ℓ w)
    (s : Probe G A B C O R q β r d) (ok : WideReady G A (B ∪ C) R r k)
    (pr : p ∈ R) (yp : G.Adj y p) (zp : G.Adj z p)
    (cap : ℓ+2 ≤ k) (hi : i ≤ ℓ) :
    (exceptRows G A p ℓ w i).card ≤ r := by
  by_contra! big
  let L := insert p ((range (ℓ+1)).image w)
  have sub : L ⊆ R := by
    refine insert_subset_iff.mpr ⟨pr,?_⟩
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact s.keepT (a.inside j)
  have size : L.card ≤ k := by
    have c : ((range (ℓ+1)).image w).card ≤ ℓ+1 := card_image_le.trans (card_range _).le
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right c 1).trans cap)
  have ax : exceptRows G A p ℓ w i ⊆ A := (filter_subset _ _).trans hits_sub
  have inL : w i ∈ L := mem_insert_of_mem
    (mem_image_of_mem w (mem_range.mpr (Nat.lt_succ_of_le hi)))
  obtain ⟨x,xm,b,f,c,test,two⟩ := ok.force_T s.parts s.crit sub size ax big (a.inside i) inL
  obtain ⟨xp,nearby⟩ := mem_filter.mp xm
  exact a.one_exception s.parts c yp zp (hits_iff.mp xp).2 nearby test two

end Erdos917.Profile
