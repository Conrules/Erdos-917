import Erdos917.BudgetCommon

/-!
# Counting missing pairs over a subset of the matched cover
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

theorem split_cost (G : SimpleGraph V) (B : Finset V) (sub : C ⊆ A) :
    holes G (A \ C) B + holes G C B = holes G A B := sum_sdiff sub

theorem paired_subset (h : CoverMatch G A U f) (sub : C ⊆ A \ U) :
    C ∪ C.image f ⊆ A := by
  apply union_subset (fun _ m => (mem_sdiff.mp (sub m)).1)
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact h.stable.sub (h.mate _ (sub hp))

theorem paired_disjoint (h : CoverMatch G A U f) (sub : C ⊆ A \ U) :
    Disjoint C (C.image f) := by
  apply Finset.disjoint_left.mpr
  intro x hx m
  obtain ⟨p,hp,rfl⟩ := mem_image.mp m
  exact (mem_sdiff.mp (sub hx)).2 (h.mate _ (sub hp))

theorem paired_cost (h : CoverMatch G A U f) (sub : C ⊆ A \ U)
    (cost : ∀ x ∈ A \ U, j ≤ lackIn G B x + lackIn G B (f x)) :
    C.card*j ≤ holes G (C ∪ C.image f) B := by
  have inj : Set.InjOn f (↑C : Set V) := fun _ hx _ hy => h.inj (sub hx) (sub hy)
  have t := sum_le_sum (s := C) fun x hx => cost _ (sub hx)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at t
  unfold holes
  rw [sum_union (paired_disjoint h sub),sum_image inj]
  exact t

theorem pair_costs (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (m : CoverSupply G b B W T Q d r j)
    (h : CoverMatch G A U f) (hd : 0 < d) (half : d ≤ 2*r) :
    ∀ x ∈ A \ U, j ≤ lackIn G B x + lackIn G B (f x) := by
  obtain ⟨_,color⟩ := an.reverse.binary crit le nar
  obtain ⟨_,k⟩ := m.stable.matching color
  intro x hx
  exact m.pair k an.reverse crit le nar hd half (mem_sdiff.mp hx).1
    (h.stable.sub (h.mate _ hx)) (h.edge _ hx)

theorem at_cover (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (hd : 0 < d) (half : d ≤ 2*r) (eq : i = (A \ U).card) :
    i * j ≤ holes G A B := by
  obtain ⟨_,color⟩ := an.binary crit le nar
  obtain ⟨_,h⟩ := l.stable.matching color
  rw [eq]
  exact (paired_cost h (Subset.refl _) (pair_costs an crit le nar m h hd half)).trans
    (holes_mono (le_refl G) (paired_subset h (Subset.refl _)) (Subset.refl _))

end Erdos917.Budget
