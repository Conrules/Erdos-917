import Erdos917.Pinning
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two alternatives at the center of a neighborhood

If a deletion map has at most two frequent colors, remove the rare
classes from the neighborhood along with the other endpoint. Otherwise
the first endpoint is eligible for the exceptional-edge count.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {S T : Set V} {x : V} {k : ℕ}

/-- A proper coloring on a vertex set using a list of size at most two.
The values off the vertex set are unrestricted. -/
def TwoOn (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ (f : V → Fin 5) (P : Finset (Fin 5)), P.card ≤ 2 ∧
    (∀ u ∈ S, f u ∈ P) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v

theorem TwoOn.mono (h : TwoOn G S) (le : T ⊆ S) : TwoOn G T := by
  obtain ⟨f,P,c,mem,proper⟩ := h
  exact ⟨f,P,c,fun u hu => mem u (le hu),fun u hu v hv => proper u (le hu) v (le hv)⟩

/-- In the second alternative, every coloring after deletion omits a
non-conflict color on the surviving neighbors of the center. -/
def Narrow (G F : SimpleGraph V) : Prop :=
  ∀ x, TwoOn G (F.neighborSet x) ∨
    ∀ y, F.Adj x y → ∀ f : V → Fin 5, ProperOff G x y f → ¬ Full F.Adj x y f

variable [Fintype V]

def Thin (G : SimpleGraph V) (k : ℕ) (x : V) : Prop :=
  ∃ (y : V) (f : V → Fin 5), G.Adj x y ∧ ProperOff G x y f ∧ (heavy G x f k).card ≤ 2

/-- Isolate the rare color classes at a single vertex. -/
theorem Thin.cut (ht : Thin G k x) :
    ∃ C : Finset V, C.card ≤ 5 * k + 1 ∧ TwoOn G {u | G.Adj x u ∧ u ∉ C} := by
  obtain ⟨y,f,_,h,small⟩ := ht
  let L := univ.filter fun a => (shade G x f a).card < k
  let bad := L.biUnion (shade G x f)
  let C := insert y bad
  have size : bad.card ≤ 5 * k := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _a ∈ L, k := sum_le_sum fun _ ha => (mem_filter.mp ha).2.le
      _ = L.card * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right k (by simpa using card_le_univ L)
  have ok (u : V) (hu : G.Adj x u ∧ u ∉ C) : u ≠ x ∧ u ≠ y :=
    ⟨hu.1.ne.symm,fun e => hu.2 (mem_insert.mpr (.inl e))⟩
  refine ⟨C,(card_insert_le _ _).trans (Nat.add_le_add_right size 1),
    f,heavy G x f k,small,?_,fun u hu _ _ e => h.validAt (ok u hu) e⟩
  intro u hu
  have hx : G.Adj x u := hu.1
  refine mem_filter.mpr ⟨mem_univ _,h.validAt (ok u hu) hx.symm,?_⟩
  by_contra! lt
  have hl : f u ∈ L := mem_filter.mpr ⟨mem_univ _,lt⟩
  have hb : u ∈ bad := mem_biUnion.mpr
    ⟨f u,hl,mem_filter.mpr ⟨mem_univ _,hx,rfl⟩⟩
  exact hu.2 (mem_insert_of_mem hb)

/-- All vertex choices are simultaneous. -/
theorem vertexCuts (G : SimpleGraph V) (k : ℕ) :
    ∃ C : V → Finset V, (∀ x, (C x).card ≤ 5 * k + 1) ∧
      ∀ x, Thin G k x → TwoOn G {u | G.Adj x u ∧ u ∉ C x} := by
  have single (x : V) : ∃ C : Finset V, C.card ≤ 5 * k + 1 ∧
      (Thin G k x → TwoOn G {u | G.Adj x u ∧ u ∉ C}) := by
    by_cases h : Thin G k x
    · obtain ⟨C,c,t⟩ := h.cut
      exact ⟨C,c,fun _ => t⟩
    exact ⟨∅,by simp,fun ht => (h ht).elim⟩
  choose C hc using single
  exact ⟨C,fun x => (hc x).1,fun x => (hc x).2⟩

end Erdos917
