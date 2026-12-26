import Erdos917.RadixLinear

/-!
# Multiplication of two linear forms

The tag of a product is the sum of the two input tags. An assignment
for the product must agree with all these products, so no inference
can be made from an accidental collision of tags.
-/

namespace Erdos917.Radix
open Finset

def blend (n : ℕ) (tag : ℕ → ℕ) (f g : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n, if tag i + tag j = k then f i*g j else 0

theorem abs_sum_bound {A : ℕ} {s : Finset ℕ} {f : ℕ → ℤ}
    (h : ∀ i ∈ s, (f i).natAbs ≤ A) : (∑ i ∈ s, f i).natAbs ≤ s.card * A := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card*A)]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

theorem blend_bound {a b n : ℕ} (tag : ℕ → ℕ) {f g : ℕ → ℤ}
    (F : ∀ i < n, (f i).natAbs ≤ a) (G : ∀ i < n, (g i).natAbs ≤ b) (k : ℕ) :
    (blend n tag f g k).natAbs ≤ n*n*a*b := by
  rw [show n*n*a*b = (range n).card*((range n).card*(a*b)) by rw [card_range]; ring]
  refine abs_sum_bound fun i hi => abs_sum_bound fun j hj => ?_
  by_cases e : tag i + tag j = k
  · simpa only [if_pos e,Int.natAbs_mul] using Nat.mul_le_mul (F i (mem_range.mp hi))
      (G j (mem_range.mp hj))
  simp [e]

theorem blend_eval {R : Type*} [CommRing R] {n m : ℕ} {tag : ℕ → ℕ}
    (ht : ∀ i < n, ∀ j < n, tag i + tag j < m)
    (f g : ℕ → ℤ) (y : ℕ → R) :
    ∑ k ∈ range m, (blend n tag f g k : R) * y k =
      ∑ i ∈ range n, ∑ j ∈ range n, (f i : R) * g j * y (tag i + tag j) := by
  simp only [blend,Int.cast_sum,Int.cast_ite,Int.cast_mul,Int.cast_zero,
    sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq,if_pos (mem_range.mpr (ht i (mem_range.mp hi) j (mem_range.mp hj)))]

theorem Represents.product {n m w : ℕ} {tag : ℕ → ℕ} {x y : ℕ → ℝ} {p q : Code} {a b : ℝ}
    (u : Represents w n tag x p a) (v : Represents w n tag x q b)
    (ht : ∀ i < n, ∀ j < n, tag i + tag j < m)
    (hy : ∀ i < n, ∀ j < n, y (tag i + tag j) = x i * x j) :
    Represents w m id y (Code.product n p q) (a*b) := by
  obtain ⟨f,F,A,X⟩ := u
  obtain ⟨g,G,B,Y⟩ := v
  refine ⟨blend n tag f g,fun i _ => blend_bound tag F G i,?_,?_⟩
  · have eq : (Code.product n p q).value = p.value * q.value := by
      simp only [Code.product,Code.value,Nat.cast_add,Nat.cast_mul]
      ring
    have ev := blend_eval ht f g (fun k => (base w : ℤ)^k)
    simp only [Int.cast_id] at ev
    simp only [id_eq,ev,eq,A,B,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  simp only [X,Y,sum_mul,mul_sum,blend_eval ht f g y]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [hy i (mem_range.mp hi) j (mem_range.mp hj)]
  ring

end Erdos917.Radix
