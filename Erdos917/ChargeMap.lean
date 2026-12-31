import Erdos917.ChargeRates

/-!
# Classes of vertices and a choice of one endpoint class on every edge
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

structure Network (V I : Type*) where
  graph : SimpleGraph V
  tag : V → I
  fee : V → V → I
  sym : ∀ x y, fee x y = fee y x
  ends : ∀ x y, graph.Adj x y → fee x y = tag x ∨ fee x y = tag y

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}

def Network.part (F : Network V I) (i : I) : Finset V :=
  univ.filter (fun x => F.tag x = i)

def Network.away (F : Network V I) (i : I) : Finset V :=
  univ.filter (fun x => F.tag x ≠ i)

def Network.near (F : Network V I) (X : Finset V) (x : V) : Finset V :=
  X.filter (F.graph.Adj x)

def Network.seeds (F : Network V I) (x : V) : Finset V :=
  (F.near (F.away (F.tag x)) x).filter (fun y => F.fee x y = F.tag y)

def Network.inside (F : Network V I) (x : V) : Finset V :=
  F.near (F.part (F.tag x)) x

def Network.far (F : Network V I) (x : V) : Finset V :=
  F.near (F.away (F.tag x)) x

def Network.unitCost (F : Network V I) (d : Rates) (x y : V) : ℝ :=
  if F.graph.Adj x y then (if F.tag x = F.tag y then 1 else 1/d.t) else 0

def Network.mixed (F : Network V I) (x y z : V) : Prop :=
  F.graph.Adj x y ∧ F.graph.Adj x z ∧ F.graph.Adj y z ∧
  ¬(F.fee x y = F.fee x z ∧ F.fee x y = F.fee y z)

def Network.exceptions (F : Network V I) : ℝ :=
  ∑ x, ∑ y, ∑ z, if F.mixed x y z then 1 else 0

theorem in_part : x ∈ F.part i ↔ F.tag x = i := by simp [Network.part]

theorem in_away : x ∈ F.away i ↔ F.tag x ≠ i := by simp [Network.away]

theorem split_sum (F : Network V I) (i : I) (w : V → ℝ) :
    ∑ x, w x = (∑ x ∈ F.part i, w x) + ∑ x ∈ F.away i, w x :=
  (sum_filter_add_sum_filter_not univ (fun x => F.tag x = i) w).symm

theorem in_seeds : z ∈ F.seeds x ↔
    F.graph.Adj x z ∧ F.tag z ≠ F.tag x ∧ F.fee x z = F.tag z := by
  simp only [Network.seeds,Network.near,mem_filter,in_away]
  tauto

theorem in_inside : z ∈ F.inside y ↔ F.graph.Adj y z ∧ F.tag z = F.tag y := by
  simp only [Network.inside,Network.near,mem_filter,in_part,and_comm]

theorem first_mixed (hx : x ∈ F.part i) (hy : y ∈ F.near (F.part i) x)
    (hz : z ∈ F.seeds x ∩ F.seeds y) : F.mixed x y z := by
  obtain ⟨yi,xy⟩ := mem_filter.mp hy
  have hxy := (in_part.mp hx).trans (in_part.mp yi).symm
  have fee : F.fee x y = F.tag x := (F.ends x y xy).elim id (fun h => h.trans hxy.symm)
  obtain ⟨xz,ne,fz⟩ := in_seeds.mp (mem_inter.mp hz).1
  exact ⟨xy,xz,(in_seeds.mp (mem_inter.mp hz).2).1,fun h =>
    ne (fz.symm.trans (h.1.symm.trans fee))⟩

theorem second_mixed (hx : x ∈ F.part i) (hy : y ∈ F.away i) (hz : z ∈ F.away i)
    (xy : F.graph.Adj x y) (xz : F.graph.Adj x z) (yz : F.graph.Adj y z) :
    z ∈ F.seeds x ∩ F.inside y ∨ F.mixed x y z := by
  by_cases h : F.fee x y = F.fee x z ∧ F.fee x y = F.fee y z
  · have yx : F.tag y ≠ F.tag x := by rw [in_part.mp hx]; exact in_away.mp hy
    have zx : F.tag z ≠ F.tag x := by rw [in_part.mp hx]; exact in_away.mp hz
    have ne : F.fee x y ≠ F.tag x := by
      rw [h.2]
      rcases F.ends y z yz with e|e
      · rw [e]; exact yx
      · rw [e]; exact zx
    have fy := (F.ends x y xy).resolve_left ne
    have fz := (F.ends x z xz).resolve_left (fun e => ne (h.1.trans e))
    exact Or.inl (mem_inter.mpr ⟨in_seeds.mpr ⟨xz,zx,fz⟩,
      in_inside.mpr ⟨yz,fz.symm.trans (h.1.symm.trans fy)⟩⟩)
  exact Or.inr ⟨xy,xz,yz,h⟩

omit [Fintype V]

theorem near_mem : y ∈ F.near X x ↔ y ∈ X ∧ F.graph.Adj x y := mem_filter

theorem cost_sym (F : Network V I) (d : Rates) (x y : V) :
    F.unitCost d x y = F.unitCost d y x := by
  unfold Network.unitCost
  rw [show F.graph.Adj x y ↔ F.graph.Adj y x from ⟨Adj.symm,Adj.symm⟩,
    eq_comm (a:=F.tag x)]

theorem cost_range (F : Network V I) (d : Rates) (x y : V) :
    0 ≤ F.unitCost d x y ∧ F.unitCost d x y ≤ 1 := by
  have l : 0 < 1/d.t := one_div_pos.mpr d.pos
  have u : 1/d.t ≤ 1 := (div_le_iff₀ d.pos).mpr (by simpa using d.size)
  unfold Network.unitCost
  split_ifs <;> constructor <;> linarith

end

end Erdos917.Charge
