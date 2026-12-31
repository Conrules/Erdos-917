import Erdos917.ProfilePartition

/-!
# Ordering three color classes by their cardinalities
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
  {S : Finset V} {η δ γ : ℝ} {n : ℕ}

theorem order_three (d : Fin 3 → ℕ) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ c : Fin 3, c = i ∨ c = j ∨ c = k) ∧
      d k ≤ d j ∧ d j ≤ d i := by
  rcases le_total (d 0) (d 1) with a|a
  · rcases le_total (d 1) (d 2) with b|b
    · exact ⟨2,1,0,by decide,by decide,by decide,by decide,a,b⟩
    rcases le_total (d 0) (d 2) with c|c
    · exact ⟨1,2,0,by decide,by decide,by decide,by decide,c,b⟩
    exact ⟨1,0,2,by decide,by decide,by decide,by decide,c,a⟩
  rcases le_total (d 0) (d 2) with b|b
  · exact ⟨2,0,1,by decide,by decide,by decide,by decide,a,b⟩
  rcases le_total (d 1) (d 2) with c|c
  · exact ⟨0,2,1,by decide,by decide,by decide,by decide,c,b⟩
  exact ⟨0,1,2,by decide,by decide,by decide,by decide,c,a⟩

theorem Three.divide (h : Three G S) : ∃ A B C, Division G S A B C := by
  obtain ⟨f,ok⟩ := h
  let U := fun i : Fin 3 => S.filter fun u => f u = i
  have sep {i j : Fin 3} (ne : i ≠ j) : Disjoint (U i) (U j) := by
    refine disjoint_left.mpr ?_
    intro u ui uj
    exact ne ((mem_filter.mp ui).2.symm.trans (mem_filter.mp uj).2)
  have free (i : Fin 3) : FreePart G (U i) := by
    intro u hu v hv uv
    obtain ⟨us,ui⟩ := mem_filter.mp hu
    obtain ⟨vs,vi⟩ := mem_filter.mp hv
    exact ok _ us _ vs uv (ui.trans vi.symm)
  obtain ⟨i,j,k,ij,ik,jk,all,low,high⟩ := order_three (fun i => (U i).card)
  have cover (v : V) : v ∈ S ↔ v ∈ U i ∨ v ∈ U j ∨ v ∈ U k := by
    simp only [U,mem_filter]
    have hh := all (f v)
    tauto
  refine ⟨U i,U j,U k,cover,?_,?_,free i,free j,free k,high,low⟩
  · have whole : U i ∪ U j ∪ U k = S := by
      ext v
      rw [mem_union,mem_union,cover,or_assoc]
    have dis : Disjoint (U i ∪ U j) (U k) := disjoint_union_left.mpr ⟨sep ik,sep jk⟩
    rw [← card_union_of_disjoint (sep ij),← card_union_of_disjoint dis,whole]
  · intro v hv hi
    rcases mem_union.mp hv with hj|hk
    · exact disjoint_left.mp (sep ij) hi hj
    · exact disjoint_left.mp (sep ik) hi hk

end Erdos917.Profile
