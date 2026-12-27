import Erdos917.Holes
import Erdos917.CoupledCost
import Erdos917.CommonDegree

/-!
# Ordered missing pairs in arbitrary subsets

Taking a vertex of minimum missing degree gives an elementary
inductive form of the clique bound. The two omitted colors rule
out a retained edge between two common neighbors of a triangle.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A : Finset V} {a b c x y : V}

def SparseLevel (F : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop :=
  (A.card : ℝ)^2 ≤ (k : ℝ) * holes F A A

theorem SparseLevel.one (ind : ∀ x ∈ A, ∀ y ∈ A, ¬F.Adj x y) : SparseLevel F 1 A := by
  unfold SparseLevel
  rw [holes_full ind,Nat.cast_mul,Nat.cast_one,one_mul,sq]

theorem missing_step (F : SimpleGraph V) (A : Finset V) (_hx : x ∈ A)
    (best : ∀ y ∈ A, lackIn F A x ≤ lackIn F A y) :
    let B := A.filter (F.Adj x)
    holes F B B + lackIn F A x ^ 2 ≤ holes F A A := by
  let B := A.filter (F.Adj x)
  have sub : B ⊆ A := filter_subset _ _
  have first := holes_mono (F := F) (G := F) (le_refl _) (Subset.refl B) sub
  have eq : (A \ B).card = lackIn F A x := by
    unfold lackIn
    congr 1
    ext y
    simp [B]
    tauto
  have second : lackIn F A x ^ 2 ≤ holes F (A \ B) A := by
    calc
      _ = ∑ _y ∈ A \ B, lackIn F A x := by rw [sum_const,smul_eq_mul,eq,sq]
      _ ≤ _ := sum_le_sum fun y hy => best y (mem_sdiff.mp hy).1
  have total := sum_sdiff sub (f := lackIn F A)
  change holes F B B + lackIn F A x ^ 2 ≤ _
  unfold holes at *
  linarith only [first,second,total]

theorem SparseLevel.step {k : ℕ} (pos : 0 < k)
    (all : ∀ x ∈ A, SparseLevel F k (A.filter (F.Adj x))) : SparseLevel F (k+1) A := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · unfold SparseLevel
    simp only [card_empty,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨x,hx,best⟩ := A.exists_min_image (lackIn F A) ne
  let B := A.filter (F.Adj x)
  let d := lackIn F A x
  have eq : (A.card : ℝ) = B.card + (d : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := A) (F.Adj x)).symm
  have lower : (B.card : ℝ)^2 ≤ (k : ℝ) * holes F B B := all x hx
  have count : (holes F B B : ℝ) + (d : ℝ)^2 ≤ holes F A A := by
    exact_mod_cast missing_step F A hx best
  have kp : 0 < (k : ℝ) := by exact_mod_cast pos
  unfold SparseLevel
  rw [eq,Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_left _ kp
  have s := mul_le_mul_of_nonneg_left count (show 0 ≤ (k : ℝ)*(k+1) by positivity)
  have u := mul_le_mul_of_nonneg_left lower (show 0 ≤ (k : ℝ)+1 by positivity)
  linarith only [s,u,sq_nonneg ((k : ℝ)*d-B.card)]

theorem AnchorTriple.retained_independent (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (ax : F.Adj a x) (bx : F.Adj b x) (cx : F.Adj c x)
    (ay : F.Adj a y) (by' : F.Adj b y) (cy : F.Adj c y) : ¬F.Adj x y := by
  intro xy
  let v := fourAt a b c x
  have cl := fourAt_clique t ax bx cx
  have centers (k) : Center F v k := cl k
  have r := frame_of_two (fun i j e => le (cl i j e)) (centers 0) (centers 1) (by decide)
  obtain ⟨i,hi⟩ := r.no_blank crit pair le centers y
  apply mem_labels.mp hi
  fin_cases i
  · exact ay
  · exact by'
  · exact cy
  exact xy

theorem Coupled.sparse_three (pair : Coupled G F) (crit : EdgeCritical G 5)
    (le : F ≤ G) (seen : ∀ z ∈ A, F.Adj a z) : SparseLevel F 3 A := by
  apply SparseLevel.step (k := 2) (by decide)
  intro b hb
  apply SparseLevel.step (k := 1) (by decide)
  intro c hc
  obtain ⟨hc,bc⟩ := mem_filter.mp hc
  have t : AnchorTriple F a b c := ⟨seen _ hb,seen _ hc,bc⟩
  apply SparseLevel.one
  intro x hx y hy
  obtain ⟨u,cx⟩ := mem_filter.mp hx
  obtain ⟨v,cy⟩ := mem_filter.mp hy
  obtain ⟨hx,bx⟩ := mem_filter.mp u
  obtain ⟨hy,by'⟩ := mem_filter.mp v
  exact t.retained_independent crit pair le (seen _ hx) bx cx (seen _ hy) by' cy

theorem Coupled.sparse_four (pair : Coupled G F) (crit : EdgeCritical G 5)
    (le : F ≤ G) (A : Finset V) : SparseLevel F 4 A := by
  apply SparseLevel.step (k := 3) (by decide)
  intro x _
  exact pair.sparse_three (a := x) crit le (fun _ hz => (mem_filter.mp hz).2)

end Erdos917
