import Erdos917.ProfileColors

/-!
# Renaming four distinct colors in a five-coloring
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

theorem four_names {d i j l : Fin 5} (di : d ≠ i) (dj : d ≠ j) (dl : d ≠ l)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    ∃ π : Fin 5 → Fin 5, Function.Injective π ∧ π d = 4 ∧ π i = 0 ∧
      π j = 1 ∧ π l = 2 := by
  let T : Finset (Fin 5) := {d,i,j,l}
  have size : T.card = 4 := by
    simp [T,card_insert_of_notMem,di,dj,dl,ij,il,jl]
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := T) (t := univ)
    (by rw [size,card_univ,Fintype.card_fin]; decide)
  have all : insert z T = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_insert_of_notMem hz,size,card_univ,Fintype.card_fin])
  let π := fun v : Fin 5 => if v = d then (4:Fin 5) else
    if v = i then 0 else if v = j then 1 else if v = l then 2 else 3
  let ρ := fun a : Fin 5 => if a = 4 then d else
    if a = 0 then i else if a = 1 then j else if a = 2 then l else z
  have left : Function.LeftInverse ρ π := by
    intro v
    have hv : v ∈ insert z T := all.symm ▸ mem_univ v
    simp only [T,mem_insert,mem_singleton] at hv
    simp only [T,mem_insert,mem_singleton,not_or] at hz
    rcases hv with rfl|rfl|rfl|rfl|rfl <;>
      simp [π,ρ,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,di.symm,dj.symm,dl.symm,ij.symm,il.symm,jl.symm]
  exact ⟨π,left.injective,by simp [π],by simp [π,di.symm],
    by simp [π,dj.symm,ij.symm],by simp [π,dl.symm,il.symm,jl.symm]⟩

end Erdos917.Profile
