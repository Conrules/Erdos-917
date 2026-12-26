import Erdos917.CenterLists
import Erdos917.ShiftedGreedy

/-!
# Missing degrees in a four-clique with one potentially lost edge

The weight of the two opposite vertices is bounded even if their
mutual edge survives in the original graph only. This allows charging
the endpoints of a matching in the original shore.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}

theorem marked_cost (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (ab : F.Adj a b) (ax : F.Adj a x) (bx : F.Adj b x)
    (ay : F.Adj a y) (by' : F.Adj b y) (xy : G.Adj x y) :
    2 * (Fintype.card V + 2 : ℝ) ≤
      cost F 4 a + cost F 4 b + cost F 4 x + cost F 4 y + cost F 4 a := by
  have p : AnchorTriple G a b x := ⟨le ab,le ax,le bx⟩
  have h0 : Center F (fourAt a b x y) 0 := by
    intro j h
    fin_cases j
    · exact (h rfl).elim
    · exact ab
    · exact ax
    · exact ay
  have h1 : Center F (fourAt a b x y) 1 := by
    intro j h
    fin_cases j
    · exact ab.symm
    · exact (h rfl).elim
    · exact bx
    · exact by'
  have r := frame_of_two (fourAt_clique p (le ay) (le by') xy) h0 h1 (by decide)
  have bound := r.marked_degree crit pair le h0
  rw [Fin.sum_univ_four] at bound
  change 2*Fintype.card V ≤ lack F a + lack F b + lack F x + lack F y + lack F a + 6 at bound
  unfold cost
  norm_cast
  omega

theorem GreedyTriangle.marked_common (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V+2-cost F 4 a-cost F 4 b)*cost F 4 c +
      (cost F 4 c-cost F 4 b) * (overlap F a b + 5 : ℝ) +
      (common3 F a b c).card * (2*(Fintype.card V+2 : ℝ) -
        (cost F 4 a + cost F 4 b + cost F 4 c) - cost F 4 a - cost F 4 c) +
      shoreExtra F a b c ≤ totalCost F 4 + 2*cost F 4 c := by
  apply h.nested_with
  intro z hz
  obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
  linarith only [marked_cost crit pair le h.ab h.ac h.bc az bz (le cz)]

theorem CoverMatch.extra {I A : Finset V} {f : V → V} {m : ℕ} {r w : ℝ}
    (h : CoverMatch G A I f) (size : m ≤ (A \ I).card)
    (small : ∀ x ∈ A, r ≤ cost F 4 x)
    (pay : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → w ≤ (cost F 4 x - r) + (cost F 4 y - r)) :
    (m : ℝ) * w ≤ extraCost F A r := by
  by_cases pos : 0 ≤ w
  · have pay' := sum_le_sum (s := A \ I) fun x hx =>
      pay x (mem_sdiff.mp hx).1 _ (h.stable.sub (h.mate x hx)) (h.edge x hx)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib] at pay'
    have sub : (A \ I).image f ⊆ I := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact h.mate _ hx
    have dis : Disjoint (A \ I) ((A \ I).image f) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (sub hy)
    have sum := extra_nested small sdiff_subset (sub.trans h.stable.sub) dis r
    rw [sub_self,mul_zero,add_zero,extraCost,extraCost,sum_image h.inj] at sum
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) pos).trans (pay'.trans sum)
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.mp pos).le).trans
    (sum_nonneg fun x hx => sub_nonneg.mpr (small x hx))

theorem ShoreData.marked {m i q : ℕ} (h : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z) :
    (m : ℝ) * (2*(Fintype.card V+2 : ℝ) -
      (cost F 4 a + cost F 4 b + cost F 4 c) - cost F 4 a - cost F 4 b) ≤
      extraCost F (shore F a b c) (cost F 4 a) := by
  obtain ⟨I,hI,size,_⟩ := h.reports
  obtain ⟨g,binary⟩ := (shore_anchors t.ab t.ac t.bc).binary crit le pair.narrow
  obtain ⟨f,matchI⟩ := hI.matching binary
  apply matchI.extra size minimum
  intro x hx y hy xy
  obtain ⟨bx,cx⟩ := ((mem_shore F).mp hx).2.2
  obtain ⟨by',cy⟩ := ((mem_shore F).mp hy).2.2
  linarith only [marked_cost crit pair le t.bc bx cx by' cy xy]

end Erdos917
