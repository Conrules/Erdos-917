import Erdos917.MissShared

/-!
# A vertex receiving ten charges has at most one neighbor in each singleton cell
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

noncomputable def terminals (G F : SimpleGraph V) (v : Fin 4 → V) :=
  univ.filter fun z => 10 ≤ stopCount G F v z

@[simp] theorem mem_terminals : z ∈ terminals G F v ↔ 10 ≤ stopCount G F v z := by
  simp [terminals]

theorem FourFrame.terminal_private (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (high : 10 ≤ stopCount G F v z) (j : Fin 4) :
    ∃ x : V, ∀ y ∈ cell F v j, G.Adj z y → y = x := by
  obtain ⟨k,x,t,h⟩ := r.hit_each crit pair le all high j
  have kj := (h.source t r crit pair all le).diff
  obtain ⟨f,off,eq⟩ := h.witness
  refine ⟨x,fun y hy adj => ?_⟩
  by_contra ne
  have fixed := r.fixed pair.narrow le (all k) t.out t.seen off kj
    (fun _ b => cell_sees hy b) ne
  exact off.validAt ⟨(cell_sees hy kj).ne.symm,ne⟩ adj.symm (fixed.trans eq.symm)

theorem FourFrame.single_neighbors (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (high : 10 ≤ stopCount G F v z) :
    (univ.filter fun p => (labels F v p).card = 1 ∧ F.Adj z p).card ≤ 4 := by
  choose x hx using r.terminal_private crit pair le all high
  have sub : (univ.filter fun p => (labels F v p).card = 1 ∧ F.Adj z p) ⊆ univ.image x := by
    intro p hp
    obtain ⟨one,adj⟩ := (mem_filter.mp hp).2
    obtain ⟨j,eq⟩ := card_eq_one.mp one
    have out : p ∉ Set.range v := by
      rintro ⟨i,rfl⟩
      exact mem_labels.mp (show i ∈ labels F v z by
        rw [r.hidden_all crit pair le all high]
        exact mem_univ _) adj.symm
    exact mem_image.mpr ⟨j,mem_univ _,(hx j _ (mem_cell.mpr ⟨out,eq⟩) (le adj)).symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem FourFrame.terminal_missing (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a)
    (high : 10 ≤ stopCount G F v z) :
    (univ.filter fun p => (labels F v p).card = 1).card + (terminals G F v).card ≤
      lack F z + 4 := by
  have h (p : V) : (if (labels F v p).card = 1 then 1 else 0 : ℕ) +
      (if 10 ≤ stopCount G F v p then 1 else 0) ≤
      (if ¬F.Adj z p then 1 else 0) + (if (labels F v p).card = 1 ∧ F.Adj z p then 1 else 0) := by
    by_cases u : 10 ≤ stopCount G F v p
    · have ne := r.heavy_independent crit pair le all high u
      have non : ¬F.Adj z p := fun e => ne (le e)
      simp [r.hidden_all crit pair le all u,non,u]
    by_cases adj : F.Adj z p
    · simp [u,adj]
    simp [u,adj]
    split <;> omega
  have s := sum_le_sum (s:=univ) fun p _ => h p
  simp only [sum_add_distrib,← card_filter] at s
  unfold terminals lack
  exact s.trans (Nat.add_le_add_left (by apply r.single_neighbors crit pair le all high) _)

end Erdos917
