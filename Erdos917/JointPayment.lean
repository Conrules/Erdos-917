import Erdos917.InternalRows

/-!
# Joint internal and exterior nonedge counts

Write m for the size of the cover and r for the number of independent
targets. Together the internal and exterior nonedges cover the squares
of the independent shore and of the targets, up to a linear loss.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a : V}
    {A T U : Finset V} {g : V → Fin 5}

theorem MaxStable.split_holes (h : MaxStable G A U) (le : F ≤ G) :
    U.card*U.card + 2*holes F (A \ U) A ≤
      holes F A A + (A \ U).card * (A \ U).card := by
  let C := A \ U
  have part (S : Finset V) : holes F S A = holes F S C + holes F S U := by
    have d : Disjoint C U := sdiff_disjoint
    rw [← holes_disjoint F S d]
    exact congrArg (holes F S) (sdiff_union_of_subset h.sub).symm
  have sum : holes F A A = holes F C A + holes F U A := by
    rw [holes_reverse F C A,holes_reverse F U A]
    exact part A
  have eq := holes_full (F := F) (A := U) (B := U) fun x hx y hy e =>
    h.ind x hx y hy (le e)
  have cap : holes F C C ≤ C.card * C.card := by
    rw [holes_card]
    exact (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
  have cu := part U
  rw [eq,holes_reverse F U C] at cu
  have cc := part C
  change U.card*U.card + 2*holes F C A ≤ holes F A A + C.card*C.card
  omega

theorem MaxStable.cover_missing (h : MaxStable G A U)
    (bin : BinaryOn G A g) (le : F ≤ G) :
    (A \ U).card * (A \ U).card ≤ holes F (A \ U) A := by
  have p := sum_le_sum (s := A \ U) fun x hx => h.row_floor bin le (mem_sdiff.mp hx).1
  rwa [sum_const,smul_eq_mul] at p

theorem MaxStable.two_squares (h : MaxStable G A U)
    (bin : BinaryOn G A g) (le : F ≤ G) :
    U.card*U.card + (A \ U).card * (A \ U).card ≤ holes F A A := by
  have p := h.split_holes le
  have q := h.cover_missing bin le
  omega

theorem joint_payment {m r k w e d y : ℕ} (inside : m*m + k*r ≤ d+k*(m+1))
    (floor : m*m ≤ d) (limit : k ≤ m) (count : r ≤ k+w)
    (outside : w*(r-1) ≤ e) (size : r ≤ y) :
    m*m + r*r ≤ 2*d + e + 2*y := by
  rcases le_total r m with small | large
  · have h := Nat.mul_le_mul small small
    omega
  have ext : r*r ≤ k*r+e+r := by
    have p := Nat.mul_le_mul_right (r-1) count
    rw [add_mul] at p
    have q := Nat.mul_le_mul_left k (Nat.sub_le r 1)
    have s := Nat.mul_le_mul_left r (show r ≤ r-1+1 by omega)
    rw [mul_add,mul_one] at s
    omega
  have left := Nat.mul_le_mul_right m limit
  have right := Nat.mul_le_mul_left k large
  rw [mul_add,mul_one] at inside
  omega

variable [Fintype V]

theorem WitnessSet.two_squares (h : WitnessSet G F a A T) (s : MaxStable G A U)
    (bin : BinaryOn G A g) (le : F ≤ G) :
    U.card*U.card + T.card*T.card ≤
      holes F A A + holes F A (absent F a \ A) + 2*A.card := by
  have count := (h.witness_rows le s.ind).trans
    (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)
  have pay := joint_payment (s.internal_rows bin le h.sub) (s.cover_missing bin le)
    (card_le_card (filter_subset _ _)) count (outside_payment F a h.sub) (card_le_card h.sub)
  have part := s.split_holes le
  omega

end Erdos917
