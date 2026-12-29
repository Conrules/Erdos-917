import Erdos917.EdgePackRobust

/-!
# Controlling the number of matchings through each vertex
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


variable {d : ℕ}

noncomputable def loadAt (Z : Finset (V × V)) (x : V) :=
  (Z.filter fun e => e.1 = x).card

noncomputable def full [Fintype V] (Z : Finset (V × V)) (d : ℕ) :=
  univ.filter fun x => d ≤ loadAt Z x

theorem full_le [Fintype V] (Z : Finset (V × V)) (d : ℕ) :
    (full Z d).card*d ≤ Z.card := by
  have eq : ∑ x : V, loadAt Z x = Z.card := by
    have e (x : V) : loadAt Z x = ∑ e ∈ Z, if e.1 = x then 1 else 0 := by
      simp only [loadAt,sum_boole,Nat.cast_id]
    simp_rw [e]
    rw [sum_comm]
    simp
  calc
    _ = ∑ _x ∈ full Z d, d := by simp
    _ ≤ ∑ x ∈ full Z d, loadAt Z x := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ x : V, loadAt Z x := sum_le_sum_of_subset (subset_univ _)
    _ = _ := eq

noncomputable def enlarge {i : ℕ} (Z : Finset (V × V)) (f g : Fin i → V) :=
  (Z ∪ univ.image fun j => (f j,g j)) ∪ univ.image fun j => (g j,f j)

theorem extra {i : ℕ} {f g : Fin i → V} (mat : InducedMatching G f g) (x : V) :
    loadAt (enlarge ∅ f g) x ≤ 1 := by
  obtain ⟨l,r,h⟩ := mat.endpoints
  unfold loadAt
  apply card_le_one.mpr
  intro a ha b hb
  simp only [enlarge,empty_union,mem_filter,mem_union,mem_image,mem_univ,true_and] at ha hb
  obtain ⟨(⟨u,rfl⟩|⟨u,rfl⟩),ax⟩ := ha <;>
    obtain ⟨(⟨v,rfl⟩|⟨v,rfl⟩),bx⟩ := hb
  · rw [l (ax.trans bx.symm)]
  · exact (h u v (ax.trans bx.symm)).elim
  · exact (h v u (bx.trans ax.symm)).elim
  · rw [r (ax.trans bx.symm)]

theorem loads [Fintype V] {i : ℕ} {f g : Fin i → V} (mat : InducedMatching G f g)
    (prior : ∀ x, loadAt Z x ≤ d)
    (avoids : ∀ j, f j ∉ full Z d ∧ g j ∉ full Z d) :
    ∀ x, loadAt (enlarge Z f g) x ≤ d := by
  intro x
  have eq : enlarge Z f g = Z ∪ enlarge ∅ f g := by
    simp [enlarge,union_assoc]
  have le : loadAt (enlarge Z f g) x ≤ loadAt Z x + loadAt (enlarge ∅ f g) x := by
    rw [eq]
    unfold loadAt
    rw [filter_union]
    exact card_union_le _ _
  by_cases low : loadAt Z x < d
  · exact le.trans (le_trans (Nat.add_le_add_left (extra mat x) _) low)
  have high : x ∈ full Z d := mem_filter.mpr ⟨mem_univ _,le_of_not_gt low⟩
  have zero : loadAt (enlarge ∅ f g) x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro a ha
    simp only [enlarge,empty_union,mem_filter,mem_union,mem_image,mem_univ,true_and] at ha
    rcases ha with ⟨(⟨j,rfl⟩|⟨j,rfl⟩),ax⟩
    · exact (avoids j).1 ((show f j = x from ax).symm ▸ high)
    · exact (avoids j).2 ((show g j = x from ax).symm ▸ high)
  rw [zero,add_zero] at le
  exact le.trans (prior x)

end Erdos917.EdgePack
