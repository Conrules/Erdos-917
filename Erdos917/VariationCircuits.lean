import Erdos917.VariationDistinct

/-!
# Cost of removing one arc from the directed triangle count
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {D F : Finset (V × V)} {x y z u : V} {r k L m E : ℝ}

def circuit (D : Finset (V × V)) (x y z : V) : ℝ :=
  if (x,y) ∈ D ∧ (y,z) ∈ D ∧ (z,x) ∈ D then 1 else 0

def circuits (D : Finset (V × V)) : ℝ :=
  ∑ x, ∑ y, ∑ z, circuit D x y z

def returns (D : Finset (V × V)) (x y : V) : Finset V :=
  univ.filter fun z => (y,z) ∈ D ∧ (z,x) ∈ D

def throughArc (D : Finset (V × V)) (u v x y z : V) : ℝ :=
  if x = u ∧ y = v then circuit D x y z else 0

theorem set_circuit (D : Finset (V × V)) (x y : V) :
    (∑ z, circuit D x y z) = if (x,y) ∈ D then ((returns D x y).card:ℝ) else 0 := by
  by_cases h : (x,y) ∈ D <;> simp [circuit,h,returns]

theorem sum_through (e : (x,y) ∈ D) :
    (∑ a, ∑ b, ∑ c, throughArc D x y a b c) = ((returns D x y).card:ℝ) := by
  simp only [throughArc,ite_and]
  rw [sum_eq_single x]
  · rw [sum_eq_single y]
    · simp [set_circuit,e]
    · intro b _ h
      simp [h]
    simp
  · intro a _ h
    simp [h]
  simp

omit [Fintype V] in
theorem circuit_rotate (D : Finset (V × V)) (a b c : V) :
    circuit D a b c = circuit D c a b := by
  simp only [circuit,and_comm,and_assoc]

omit [Fintype V] in
theorem circuit_drop (D : Finset (V × V)) (x y a b c : V) :
    circuit D a b c ≤ circuit (D.erase (x,y)) a b c +
      throughArc D x y a b c + throughArc D x y c a b + throughArc D x y b c a := by
  unfold throughArc
  rw [← circuit_rotate D c a b,← circuit_rotate D a b c]
  by_cases h : a = x ∧ b = y ∨ c = x ∧ a = y ∨ b = x ∧ c = y
  · have u : 0 ≤ circuit (D.erase (x,y)) a b c := by unfold circuit; split <;> norm_num
    have v : 0 ≤ circuit D a b c := by unfold circuit; split <;> norm_num
    split_ifs <;> first | linarith only [u,v] | tauto
  push Not at h
  obtain ⟨ab,ca,bc⟩ := h
  have h₁ : (a,b) ≠ (x,y) := by simp; exact ab
  have h₂ : (c,a) ≠ (x,y) := by simp; exact ca
  have h₃ : (b,c) ≠ (x,y) := by simp; exact bc
  simp [circuit,h₁,h₂,h₃,show ¬(a=x ∧ b=y) from fun t => ab t.1 t.2,
    show ¬(c=x ∧ a=y) from fun t => ca t.1 t.2,show ¬(b=x ∧ c=y) from fun t => bc t.1 t.2]

theorem erase_circuits (e : (x,y) ∈ D) :
    circuits D ≤ circuits (D.erase (x,y))+3*(returns D x y).card := by
  have total := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ =>
    sum_le_sum (s:=univ) fun c _ => circuit_drop D x y a b c
  simp only [sum_add_distrib] at total
  have one := Selector.cycle_sum (throughArc D x y)
  have two := Selector.cycle_sum (fun a b c => throughArc D x y c a b)
  unfold circuits
  linarith only [total,one,two,sum_through e]

end

end Erdos917.Variation
