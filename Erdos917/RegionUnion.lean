import Erdos917.RegionDye

/-!
# Recoloring both endpoints in the union of two neighborhoods
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

noncomputable def repaint (x y : V) (f : V → Fin 5) (z : V) : Fin 3 :=
  if z = x then 0 else if z = y then 1 else ⟨(f z).val % 3,Nat.mod_lt _ (by decide)⟩

theorem Test.left (p : Test G x y f z) (zx : G.Adj z x) :
    repaint x y f z ≠ 0 := by
  by_cases e : z = y
  · rw [repaint,if_neg zx.ne,if_pos e]; decide
  intro eq
  have a := congrArg Fin.val eq
  rcases (p zx.ne e).1 zx with h|h <;> simp [repaint,zx.ne,e,h] at a

theorem Test.right (p : Test G x y f z) (zy : G.Adj z y) :
    repaint x y f z ≠ 1 := by
  by_cases e : z = x
  · simp [repaint,e]
  intro eq
  have a := congrArg Fin.val eq
  rcases (p e zy.ne).2 zy with h|h <;> simp [repaint,zy.ne,e,h] at a

theorem Test.small (p : Test G x y f z) (n : G.Adj z x ∨ G.Adj z y)
    (zx : z ≠ x) (zy : z ≠ y) : (f z).val < 3 := by
  rcases n with h|h
  · rcases (p zx zy).1 h with e|e <;> rw [e] <;> decide
  · rcases (p zx zy).2 h with e|e <;> rw [e] <;> decide

theorem Dye.separate (p : Dye G x y r f) (xy : G.Adj x y)
    (uok : Test G x y f u) (vok : Test G x y f v)
    (un : G.Adj u x ∨ G.Adj u y) (vn : G.Adj v x ∨ G.Adj v y)
    (uv : G.Adj u v) : repaint x y f u ≠ repaint x y f v := by
  by_cases ux : u = x
  · subst u
    simpa [show repaint x y f x = 0 by simp [repaint]] using (vok.left uv.symm).symm
  by_cases uy : u = y
  · subst u
    simpa [show repaint x y f y = 1 by simp [repaint,xy.ne.symm]] using (vok.right uv.symm).symm
  by_cases vx : v = x
  · subst v
    simpa [show repaint x y f x = 0 by simp [repaint]] using uok.left uv
  by_cases vy : v = y
  · subst v
    simpa [show repaint x y f y = 1 by simp [repaint,xy.ne.symm]] using uok.right uv
  have a := uok.small un ux uy
  have e := vok.small vn vx vy
  intro h
  have eq := congrArg Fin.val h
  simp only [repaint,if_neg ux,if_neg uy,if_neg vx,if_neg vy,
    Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt e] at eq
  exact p.diff uv (by omega) (Fin.ext eq)

def LocalThree (G : SimpleGraph V) (W : Finset V) (x y : V) : Prop :=
  G.Adj x y → ∃ g : V → Fin 3, ∀ u ∈ insert y W, G.Adj u x ∨ G.Adj u y →
    ∀ v ∈ insert y W, G.Adj v x ∨ G.Adj v y → G.Adj u v → g u ≠ g v

theorem Works.local_three (p : Works G x y r W) : LocalThree G W x y := by
  intro xy
  obtain ⟨f,col,ok⟩ := p xy
  have yes (u : V) (m : u ∈ insert y W) : Test G x y f u := by
    rcases mem_insert.mp m with e|e
    · exact fun _ h => (h e).elim
    · exact ok u e
  exact ⟨_,fun _ um un _ vm vn => col.separate xy (yes _ um) (yes _ vm) un vn⟩

end Erdos917.Region
