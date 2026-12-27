import Erdos917.RootedWidth

/-!
# Twelve ordered color pairs after one deletion
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {D : Type*} {G : SimpleGraph V} {v x : V} {f : V → Fin 5}

def palette (b c : Fin 5) : Finset (Fin 5 × Fin 5) :=
  univ.filter fun t => t.1 ≠ b ∧ t.1 ≠ c ∧ t.1 ≠ t.2

theorem palette_count : ∀ b c : Fin 5, b ≠ c → (palette b c).card = 12 := by
  decide +kernel

theorem largest_cell [Fintype D] {b c : Fin 5} (ne : b ≠ c)
    (p : D → Fin 5 × Fin 5) (ok : ∀ u, p u ∈ palette b c) :
    ∃ T : Finset D, Fintype.card D ≤ 12*T.card ∧ ∀ u ∈ T, ∀ z ∈ T, p u = p z := by
  let cells (t : Fin 5 × Fin 5) := univ.filter fun u => p u = t
  have sz := palette_count b c ne
  have ex : (palette b c).Nonempty := card_pos.mp (by rw [sz]; decide)
  obtain ⟨t,_,best⟩ := exists_max_image _ (fun a => (cells a).card) ex
  refine ⟨cells t,?_,fun _ hu _ hz =>
    (mem_filter.mp hu).2.trans (mem_filter.mp hz).2.symm⟩
  have all : ∑ a ∈ palette b c, (cells a).card = Fintype.card D := by
    simp only [cells,card_filter]
    rw [sum_comm]
    simp [ok]
  have sum := sum_le_sum best
  rwa [all,sum_const,smul_eq_mul,sz] at sum

theorem off_root (h : ProperOff G v x f) {u z : V}
    (hu : u ≠ v) (hz : z ≠ v) (e : G.Adj u z) : f u ≠ f z := by
  intro eq
  rcases Sym2.eq_iff.mp (h e eq) with h' | h'
  · exact hu h'.1
  exact hz h'.2

end Erdos917.Rooted
