import Erdos917.PrivateBatch
import Erdos917.MarkedCost

/-!
# Taking the external witnesses away from an internal matching

Charge a target on an internal matching edge to that edge. Also charge
a target with an internal private witness to the edge containing its
witness or the target itself. Privacy and stability imply capacity one.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a : V} {A I T X : Finset V}
    {j : V → V} {m : ℕ}

theorem WitnessSet.avoid (h : WitnessSet G F a A T) (u : CoverMatch G A I j)
    (size : (A \ I).card = m) :
    ∃ X p, PrivateBatch G F a A T X p ∧ X.card = T.card - m ∧
      Disjoint X ((A \ I) ∪ (A \ I).image j) := by
  have ex (x : V) : ∃ z, x ∈ T →
      ¬F.Adj a z ∧ G.Adj x z ∧ ∀ y ∈ T, G.Adj y z → y = x := by
    by_cases hx : x ∈ T
    · obtain ⟨z,hz⟩ := h.witnesses x hx
      exact ⟨z,fun _ => hz⟩
    exact ⟨x,fun hy => (hx hy).elim⟩
  choose p hp using ex
  let R (x c : V) := x = c ∨ x = j c ∨ p x = c
  let B := T.filter fun x => ∃ c ∈ A \ I, R x c
  have assign (x : V) : ∃ c, x ∈ B → c ∈ A \ I ∧ R x c := by
    by_cases hx : x ∈ B
    · obtain ⟨c,hc,r⟩ := (mem_filter.mp hx).2
      exact ⟨c,fun _ => ⟨hc,r⟩⟩
    exact ⟨x,fun hy => (hx hy).elim⟩
  choose f hf using assign
  have uniq (x y c : V) (hx : x ∈ T) (hy : y ∈ T) (hc : c ∈ A \ I)
      (rx : R x c) (ry : R y c) : x = y := by
    have e := u.edge _ hc
    rcases rx with ex | ex | ex <;> rcases ry with ey | ey | ey
    · exact ex.trans ey.symm
    · exact (h.ind _ hx _ hy (ex.symm ▸ ey.symm ▸ e)).elim
    · have yx := (hp y hy).2.1
      rw [ey,← ex] at yx
      exact (h.ind _ hy _ hx yx).elim
    · exact (h.ind _ hy _ hx (ey.symm ▸ ex.symm ▸ e)).elim
    · exact ex.trans ey.symm
    · apply (hp y hy).2.2 _ hx
      rw [ex,ey]
      exact e.symm
    · have xy := (hp x hx).2.1
      rw [ex,← ey] at xy
      exact (h.ind _ hx _ hy xy).elim
    · symm
      apply (hp x hx).2.2 _ hy
      rw [ex,ey]
      exact e.symm
    · apply (hp y hy).2.2 _ hx
      rw [ey,← ex]
      exact (hp x hx).2.1
  have inj : Set.InjOn f B := by
    intro x hx y hy eq
    apply uniq x y (f y) (mem_filter.mp hx).1 (mem_filter.mp hy).1 (hf _ hy).1
    · rw [← eq]
      exact (hf _ hx).2
    exact (hf _ hy).2
  have sub : B.image f ⊆ A \ I := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (hf _ hx).1
  have lo := card_le_card sub
  rw [card_image_iff.mpr inj,size] at lo
  have room : T.card - m ≤ (T \ B).card := by
    have sum : T.card ≤ (T \ B).card + B.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨X,inc,eq⟩ := exists_subset_card_eq room
  have stay : X ⊆ T := inc.trans sdiff_subset
  have safe (x : V) (hx : x ∈ X) (c : V) (hc : c ∈ A \ I) (r : R x c) : False :=
    (mem_sdiff.mp (inc hx)).2 (mem_filter.mpr ⟨stay hx,c,hc,r⟩)
  have hi (x : V) (hx : x ∈ X) : x ∈ I := by
    by_contra no
    exact safe x hx x (mem_sdiff.mpr ⟨h.sub (stay hx),no⟩) (Or.inl rfl)
  refine ⟨X,p,⟨h,stay,?_,fun x hx => (hp x (stay hx)).1,
    fun x hx => (hp x (stay hx)).2.1,fun x hx => (hp x (stay hx)).2.2⟩,eq,?_⟩
  · intro x hx mem
    have no : p x ∉ I := fun hz => u.stable.ind _ (hi x hx) _ hz (hp _ (stay hx)).2.1
    exact safe x hx (p x) (mem_sdiff.mpr ⟨mem,no⟩) (Or.inr (Or.inr rfl))
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases mem_union.mp hy with hc | hc
  · exact (mem_sdiff.mp hc).2 (hi x hx)
  obtain ⟨c,hmem,rfl⟩ := mem_image.mp hc
  exact safe _ hx _ hmem (Or.inr (Or.inl rfl))


theorem CoverMatch.remaining [Fintype V] {r w : ℝ} (u : CoverMatch G A I j)
    (size : (A \ I).card = m) (sub : X ⊆ A)
    (away : Disjoint X ((A \ I) ∪ (A \ I).image j))
    (small : ∀ x ∈ A, r ≤ cost F 4 x)
    (pay : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → w ≤ (cost F 4 x - r) + (cost F 4 y - r)) :
    extraCost F X r + m * w ≤ extraCost F A r := by
  have hb : (A \ I).image j ⊆ I := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact u.mate _ hx
  have dis : Disjoint (A \ I) ((A \ I).image j) :=
    Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (hb hy)
  have sum := extra_nested small sub (union_subset sdiff_subset (hb.trans u.stable.sub)) away r
  have bill := sum_le_sum (s := A \ I) fun x hx =>
    pay x (mem_sdiff.mp hx).1 _ (u.stable.sub (u.mate x hx)) (u.edge x hx)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,size] at bill
  rw [sub_self,mul_zero,add_zero,extraCost,extraCost,sum_union dis,sum_image u.inj] at sum
  exact (add_le_add le_rfl bill).trans sum

end Erdos917