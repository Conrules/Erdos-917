import Erdos917.Propagation

/-!
# Recovering all color rows from a small set of observations

For each coloring j, send a unit input from r along the relation whose
arcs are selected by the color of their tail. At a vertex u all the mass
is split into rows by color. When the linear combination of all rows
except possibly color b(u) vanishes, propagation follows a single common
relation. If the input also vanishes, the remaining rows vanish too.
-/

namespace Erdos917.Propagation
open Finset Module
open scoped Classical

variable {V C T : Type*} [Fintype V] [Fintype C] [Fintype T]

noncomputable def row (f : T → V → C) (p : T → V → ℚ) (a : T → ℚ) (u : V) (c : C) : ℚ :=
  ∑ j ∈ univ.filter (fun j => f j u = c), a j * p j u

noncomputable def total (p : T → V → ℚ) (a : T → ℚ) (u : V) : ℚ :=
  ∑ j, a j * p j u

variable {f : T → V → C} {p : T → V → ℚ} {a : T → ℚ} {b : V → C}

omit [Fintype V] in
theorem lump (h : ∀ u c, c ≠ b u → row f p a u c = 0)
    (u : V) (d : C → Prop) [DecidablePred d] :
    (∑ j, if d (f j u) then a j * p j u else 0) =
      if d (b u) then total p a u else 0 := by
  have collect (w : C → Prop) [DecidablePred w] :
      (∑ j, if w (f j u) then a j * p j u else 0) =
        if w (b u) then row f p a u (b u) else 0 := by
    calc
      _ = ∑ c, if w c then row f p a u c else 0 := by
        simp only [row,sum_filter,ite_sum_zero]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_eq_single (f j u)]
        · simp
        · intro c _ hc
          simp [Ne.symm hc]
        · simp
      _ = _ := by
        rw [sum_eq_single (b u)]
        · intro c _ hc
          simp [h u c hc]
        · simp
  have eq : total p a u = row f p a u (b u) := by
    simpa [total] using collect (fun _ => True)
  rw [collect d,eq]

theorem all_zero (D : V → V → C → Prop) (r : V)
    (sol : ∀ j, Solution (fun u v => D u v (f j u)) r (p j))
    (input : ∑ j, a j = 0)
    (known : ∀ u c, c ≠ b u → row f p a u c = 0) :
    ∀ u c, row f p a u c = 0 := by
  have zero : total p a = 0 := by
    apply unique_zero (E := fun u v => D u v (b u))
    intro v
    calc
      _ = ∑ j, a j * (factor V * p j v) := by
        unfold total
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = ∑ j, a j * (∑ u ∈ incoming (fun u v => D u v (f j u)) v, p j u) := by
        simp_rw [fun j => (sol j).eq v]
        simp only [ mul_add, sum_add_distrib, ← sum_mul,input,zero_mul,zero_add]
      _ = _ := by
        simp only [incoming,sum_filter,mul_sum,mul_ite,mul_zero]
        rw [sum_comm]
        exact sum_congr rfl fun u _ => lump known u (D u v)
  intro u c
  unfold row
  rw [sum_filter,lump known u (fun z => z = c),zero]
  simp

end Erdos917.Propagation
