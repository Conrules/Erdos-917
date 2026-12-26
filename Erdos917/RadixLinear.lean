import Erdos917.RadixBound

/-!
# Linear combinations of encoded polynomials

The stored natural numbers are independent of the real assignment.
For each operation we prove that the encoded coefficients still
represent the indicated real expression.
-/

namespace Erdos917.Radix
open Finset

def Code.zero : Code := ⟨0,0,0⟩
def Code.unit (w i : ℕ) : Code := ⟨base w ^ i,0,1⟩
def Code.plus (p q : Code) : Code := ⟨p.pos+q.pos,p.neg+q.neg,p.size+q.size⟩
def Code.flip (p : Code) : Code := ⟨p.neg,p.pos,p.size⟩
def Code.minus (p q : Code) : Code := p.plus q.flip
def Code.scale (k : ℕ) (p : Code) : Code := ⟨k*p.pos,k*p.neg,k*p.size⟩
def Code.product (n : ℕ) (p q : Code) : Code :=
  ⟨p.pos*q.pos+p.neg*q.neg,p.pos*q.neg+p.neg*q.pos,n*n*p.size*q.size⟩

def Represents (w n : ℕ) (tag : ℕ → ℕ) (x : ℕ → ℝ) (p : Code) (a : ℝ) : Prop :=
  ∃ f : ℕ → ℤ, (∀ i < n, (f i).natAbs ≤ p.size) ∧
    p.value = ∑ i ∈ range n, f i * (base w : ℤ) ^ tag i ∧
    a = ∑ i ∈ range n, (f i : ℝ) * x i

namespace Represents
variable {w n : ℕ} {tag : ℕ → ℕ} {x : ℕ → ℝ} {p q : Code} {a b : ℝ}

theorem zero : Represents w n tag x Code.zero 0 :=
  ⟨fun _ => 0,by simp,by simp [Code.value,Code.zero],by simp⟩

theorem unit {i : ℕ} (h : i < n) :
    Represents w n tag x (Code.unit w (tag i)) (x i) := by
  refine ⟨fun j => if i = j then 1 else 0,?_,?_,?_⟩
  · intro j _
    by_cases eq : i = j <;> simp [Code.unit,eq]
  · simp [ite_mul,h,Code.value,Code.unit]
  simp [ite_mul,h]

theorem plus (u : Represents w n tag x p a) (v : Represents w n tag x q b) :
    Represents w n tag x (p.plus q) (a+b) := by
  obtain ⟨f,F,A,X⟩ := u
  obtain ⟨g,G,B,Y⟩ := v
  refine ⟨fun i => f i + g i,fun i hi =>
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add (F i hi) (G i hi)),?_,?_⟩
  · simp only [add_mul,sum_add_distrib,← A,← B,Code.value,Code.plus,Nat.cast_add]
    ring
  simp only [Int.cast_add,add_mul,sum_add_distrib,X,Y]

theorem flip (u : Represents w n tag x p a) :
    Represents w n tag x p.flip (-a) := by
  obtain ⟨f,F,A,X⟩ := u
  refine ⟨fun i => -f i,fun i hi => by simpa [Code.flip] using F i hi,?_,?_⟩
  · simp only [neg_mul,sum_neg_distrib,← A,Code.value,Code.flip,neg_sub]
  simp only [Int.cast_neg,neg_mul,sum_neg_distrib,X]

theorem minus (u : Represents w n tag x p a) (v : Represents w n tag x q b) :
    Represents w n tag x (p.minus q) (a-b) := by
  rw [sub_eq_add_neg]
  exact u.plus v.flip

theorem scale (k : ℕ) (u : Represents w n tag x p a) :
    Represents w n tag x (p.scale k) (k*a) := by
  obtain ⟨f,F,A,X⟩ := u
  refine ⟨fun i => (k : ℤ) * f i,?_,?_,?_⟩
  · intro i hi
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left k (F i hi)
  · simp only [mul_assoc,← mul_sum,← A,Code.value,Code.scale,Nat.cast_mul,mul_sub]
  simp only [Int.cast_mul,Int.cast_natCast,mul_assoc,← mul_sum,X]

theorem lower {r : ℕ} {B : ℝ} (u : Represents w n id x p a) (ok : p.check w n r = true)
    (h : ∀ i < n, 0 ≤ x i ∧ x i ≤ B) : -((n*r : ℕ) : ℝ)*B ≤ a := by
  obtain ⟨_,F,A,X⟩ := u
  rw [X]
  exact Code.check_sum ok F A h

end Represents
end Erdos917.Radix
