import Erdos917.EdgePackLoad

/-!
# Prescribed links for an edge-disjoint family of induced matchings
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


/-- The list can prescribe the two links in any order, with repetitions. -/
inductive Schedule (G : SimpleGraph V) (m : ℕ) :
    List (Finset V) → Finset (V × V) → Prop where
  | nil : Schedule G m [] ∅
  | cons {L : List (Finset V)} {S : Finset (V × V)} {H : Finset V}
      (prior : Schedule G m L S) {f g : Fin (m+1) → V} (mat : InducedMatching G f g)
      (ok : ∀ j, f j ∈ H ∧ (f j,g j) ∉ S ∧ (g j,f j) ∉ S) :
      Schedule G m (H::L) (enlarge S f g)

theorem Schedule.packed {L : List (Finset V)} (p : Schedule G m L Z) :
    Packed G (fun _ _ => True) m L.length Z := by
  induction p with
  | nil => exact .empty
  | cons _ mat ok ih =>
    rw [List.length_cons]
    exact .add ih mat (fun j => ⟨trivial,(ok j).2⟩)

variable [Fintype V] {d h : ℕ} {R : ℝ}

theorem schedule (L : List (Finset V))
    (rob : ∀ H ∈ L, Robust G H m h R)
    (dp : 0 < d) (room : 2*(m+1)*L.length ≤ h*d)
    (edges : 2*((2*(m+1)*L.length:ℕ):ℝ) ≤ R) :
    ∃ S, Schedule G m L S ∧ ∀ x, loadAt S x ≤ d := by
  induction L with
  | nil => exact ⟨∅,.nil,fun _ => by simp [loadAt]⟩
  | cons H L ih =>
    have le : 2*(m+1)*L.length ≤ 2*(m+1)*(H::L).length :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    obtain ⟨S,prior,good⟩ := ih (fun T ht => rob T (List.mem_cons_of_mem _ ht))
      (le.trans room) (le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)) edges)
    have sz := prior.packed.size.trans le
    have small : (full S d).card ≤ h := by
      apply le_of_mul_le_mul_right _ dp
      exact (full_le S d).trans (sz.trans room)
    have bound : 2*(S.card:ℝ) ≤ R :=
      le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sz) (by norm_num)) edges
    have big := rob H List.mem_cons_self (full S d) small S bound
    unfold Cap at big
    push Not at big
    obtain ⟨i,f,g,ind,avail,high⟩ := big
    let e := Fin.castLEEmb (show m+1 ≤ i from high)
    let u := f ∘ e
    let v := g ∘ e
    have p : InducedMatching G u v := ⟨fun i j => ind.left _ _,fun i j => ind.right _ _,
      fun i j => (ind.cross _ _).trans e.injective.eq_iff⟩
    have a (j : Fin (m+1)) : restricted H (full S d) S (u j) (v j) := avail (e j)
    have ok (j : Fin (m+1)) : u j ∈ H ∧ (u j,v j) ∉ S ∧ (v j,u j) ∉ S :=
      ⟨(a j).1,(a j).2.2.2,fun z => (a j).2.2.2 (prior.packed.symm z)⟩
    exact ⟨_,.cons prior p ok,loads p good (fun j => ⟨(a j).2.1,(a j).2.2.1⟩)⟩

end Erdos917.EdgePack
