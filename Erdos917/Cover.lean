import Erdos917.Holes

/-!
# Two ways to force a missing rectangle

If both shores have small vertex covers, use the rank inequality
on their independent remainders. If both need large covers, delete
an edge of the anchor triangle. Each color that can occur on the
first shore must occupy a large class there. A large part of the
second shore uses these same colors.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A B U W : Finset V}
    {a b c : V} {p q : ℕ}

/-- A vertex cover of size strictly less than the given threshold,
expressed by its independent complement. -/
def SmallCover (G : SimpleGraph V) (A : Finset V) (p : ℕ) : Prop :=
  ∃ U : Finset V, U ⊆ A ∧ (∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) ∧ A.card < U.card + p

theorem cover_filter (big : ¬SmallCover G A p) (P : V → Prop) [DecidablePred P]
    (ind : ∀ x ∈ A, ¬P x → ∀ y ∈ A, ¬P y → ¬G.Adj x y) :
    p ≤ (A.filter P).card := by
  have size := card_filter_add_card_filter_not (s := A) P
  by_contra! h
  refine big ⟨A.filter (fun x => ¬P x),filter_subset _ _,?_,by omega⟩
  intro x hx y hy
  exact ind x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    y (mem_filter.mp hy).1 (mem_filter.mp hy).2

theorem Anchors.subsets (h : Anchors F a b c A B) (le : F ≤ G) (left : U ⊆ A)
    (right : W ⊆ B) : Anchors G a b c U W := by
  refine ⟨le h.ab,le h.ac,le h.bc,?_,?_,?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ hu hw =>
      Set.disjoint_left.mp h.disjoint (left hu) (right hw)
  · intro t ht
    exact ⟨fun hu => (h.outside t ht).1 (left hu),fun hw => (h.outside t ht).2 (right hw)⟩
  · exact fun _ hu => ⟨le (h.rows _ (left hu)).1,le (h.rows _ (left hu)).2⟩
  · exact fun _ hw => ⟨le (h.cols _ (right hw)).1,le (h.cols _ (right hw)).2⟩

/-- Two large cover numbers force their product in missing pairs. -/
theorem Anchors.large_covers (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (narrow : Narrow G F) (ha : ¬SmallCover G A p) (hb : ¬SmallCover G B q) :
    p * q ≤ Erdos917.holes F A B := by
  rcases narrow c with low | high
  · have ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y := fun x hx y hy =>
      low.link_independent h.bc.symm x (h.rows x hx).2 (le (h.rows x hx).1)
        y (h.rows y hy).2 (le (h.rows y hy).1)
    by_cases hp : p = 0
    · simp [hp]
    exact (ha ⟨A,Subset.refl A,ind,by omega⟩).elim
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le h.ac.symm))
  have miss := high a h.ac.symm f hf
  unfold Full at miss
  push Not at miss
  obtain ⟨d,dc,avoid⟩ := miss
  have bok : b ≠ c ∧ b ≠ a := ⟨h.bc.ne,h.ab.ne.symm⟩
  have bc := hf.validAt bok (le h.bc)
  have bd := avoid b h.bc.symm h.ab.ne.symm
  let K : Finset (Fin 5) := {d,f c,f b}
  let L := univ \ K
  have size : L.card ≤ 2 := by
    have eq : K.card = 3 := card_triple_eq_three_iff.mpr ⟨dc,bd.symm,bc.symm⟩
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),eq,card_univ,Fintype.card_fin]
  have ax (x : V) (hx : x ∈ A) : x ≠ c ∧ x ≠ a :=
    ⟨(h.rows x hx).2.ne.symm,fun eq => (h.outside x (.inl eq)).1 hx⟩
  have by' (y : V) (hy : y ∈ B) : y ≠ c ∧ y ≠ a :=
    ⟨(h.cols y hy).2.ne.symm,(h.cols y hy).1.ne.symm⟩
  have palette (x : V) (hx : x ∈ A) : f x ∈ L := by
    have ca := (h.rows x hx).2
    have xb := (hf.validAt bok (le (h.rows x hx).1)).symm
    have xc := hf.validAt (ax x hx) (le ca.symm)
    simp [L,K,xb,xc,avoid x ca (ax x hx).2]
  have forced (i : Fin 5) (hi : i ∈ L) : p ≤ (A.filter fun x => f x = i).card := by
    apply cover_filter ha
    intro x hx xi y hy yi e
    exact hf.validAt (ax x hx) e (same_alternative size hi (palette x hx) (palette y hy)
      (Ne.symm xi) (Ne.symm yi))
  let W := B.filter (fun y => f y ≠ f b)
  have wsize : q ≤ W.card := by
    apply cover_filter hb
    intro x hx hx' y _ hy' e
    exact hf.validAt (by' x hx) e ((not_not.mp hx').trans (not_not.mp hy').symm)
  have pay (y) (hy : y ∈ W) : p ≤ lackIn F A y := by
    obtain ⟨mem,ne⟩ := mem_filter.mp hy
    have ca := (h.cols y mem).2
    have yc := hf.validAt (by' y mem) (le ca.symm)
    have ok : f y ∈ L := by simp [L,K,ne,yc,avoid y ca (by' y mem).2]
    refine (forced _ ok).trans (card_le_card ?_)
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
      fun e => hf.validAt (by' y mem) (le e) (mem_filter.mp hx).2.symm⟩
  rw [holes_reverse]
  calc
    p * q ≤ W.card * p := by rw [mul_comm]; exact Nat.mul_le_mul_right _ wsize
    _ = ∑ _ ∈ W, p := by rw [sum_const,smul_eq_mul]
    _ ≤ Erdos917.holes F W A := sum_le_sum pay
    _ ≤ Erdos917.holes F B A := holes_mono le_rfl (filter_subset _ _) (Subset.refl A)

variable [Fintype V]

/-- Equal answers to the two cover tests force a product loss. -/
theorem Anchors.cover_test (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (narrow : Narrow G F) (ma : ∀ x ∈ A, ¬F.Adj a x)
    (mb : ∀ y ∈ B, ¬F.Adj b y) (pa : lack F a + 3*p ≤ 2*A.card)
    (pb : lack F b + 3*q ≤ 2*B.card)
    (same : SmallCover G A p ↔ SmallCover G B q) : p*q ≤ Erdos917.holes F A B := by
  by_cases s : SmallCover G A p
  · obtain ⟨W,w,iw,sw⟩ := same.mp s
    obtain ⟨U,u,iu,su⟩ := s
    have bnd := (h.subsets le u w).holes crit le
      (fun x hx => ma x (u hx)) (fun y hy => mb y (w hy)) iu iw
    exact (Nat.mul_le_mul (by omega : p ≤ 2*U.card - lack F a)
      (by omega : q ≤ 2*W.card - lack F b)).trans (bnd.trans (holes_mono le_rfl u w))
  exact h.large_covers crit le narrow s (mt same.mpr s)

end Erdos917
