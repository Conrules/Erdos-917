import Erdos917.RayCounting

/-!
# The occupied slots and the extra cost of outside colors
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

def Main (f : V → Fin 5) (k : Fin 4) (z : V) : Prop :=
  ∃ i : Fin 4, i ≠ k ∧ f z = i.castSucc

theorem occupied_sub (G : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (f : V → Fin 5) (D : Finset V) (p : V) :
    occupied G v k f D p ⊆ available G v k p := filter_subset _ _

theorem Paint.reserve (h : Paint G v k u f) (out : u ∉ Set.range v)
    (use : Usable F v k X) (ux : u ∉ X) (sub : D ⊆ X)
    (inside : X ⊆ Y) (main : ∀ z ∈ Y, Main f k z)
    (two : ∀ z ∈ X \ D, ∃ j ∈ available G v k z \ occupied G v k f D z, f z ≠ j.castSucc)
    (z : V) :
    (if z ∈ Y then 1 else 0) + (if z ∈ X \ D then 1 else 0) +
      (occupied G v k f D z).card ≤ (available G v k z).card := by
  have eq := card_sdiff_add_card_eq_card (occupied_sub G v k f D z)
  by_cases zy : z ∈ Y
  · obtain ⟨i,ne,eqi⟩ := main _ zy
    have m := h.unused out ne eqi (fun _ _ => rfl) sub use (fun d => ux (sub d))
    rw [if_pos zy,← eq]
    apply Nat.add_le_add_right
    by_cases zx : z ∈ X \ D
    · obtain ⟨j,n,diff⟩ := two _ zx
      rw [if_pos zx]
      exact one_lt_card.mpr ⟨i,m,j,n,fun e => diff (by rw [← e]; exact eqi)⟩
    · rw [if_neg zx,Nat.add_zero]
      exact card_pos.mpr ⟨i,m⟩
  · have zx : z ∉ X \ D := fun m => zy (inside (mem_sdiff.mp m).1)
    rw [if_neg zy,if_neg zx,zero_add,zero_add]
    exact card_le_card (occupied_sub _ _ _ _ _ _)

variable [Fintype V]

/-- A normalized coloring occupies a slot at every main-color vertex.
Each target in X accounts for another slot, either a blocked alternative
or a still available second choice. -/
theorem Star.slots (s : Star G F v k) (h : Paint G v k u f) (out : u ∉ Set.range v)
    (use : Usable F v k X) (ux : u ∉ X)
    (inside : X ⊆ Y) (main : ∀ z ∈ Y, Main f k z) :
    Y.card+X.card ≤ ∑ z, (available G v k z).card := by
  obtain ⟨D,paid,two⟩ := s.stop use (f := f) (fun z zm => main z (inside zm))
  have t := sum_le_sum (s := univ)
    (fun z _ => h.reserve out use ux paid.sub inside main two z)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,filter_mem_eq_inter,
    univ_inter,filter_mem_eq_inter,univ_inter] at t
  have eq := card_sdiff_add_card_eq_card paid.sub
  have j := paid.size
  omega

theorem available_total (G : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) :
    (∑ z, (available G v k z).card) = ∑ i ∈ univ.erase k, lack G (v i) := by
  have a (z : V) : available G v k z = (univ.erase k).filter (fun i => ¬ G.Adj (v i) z) := by
    ext i
    simp [available]
  simp only [a,lack,card_filter]
  rw [sum_comm]

end Erdos917.Ray
