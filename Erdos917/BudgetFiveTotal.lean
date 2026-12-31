import Erdos917.BudgetGroupCut
import Erdos917.BudgetFiveQuiet

/-!
# A joint deficit estimate for vertices shared by two matchings
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}
    {H : SimpleGraph V} {L R : V → V} {z : V}
    {J : V → Finset V} {w : V → Fin 5}
    {u v t : V}

theorem Shared.missing (h : Shared G F a b c A D L R) (le : F ≤ G) (hy : y ∈ D) :
    lackIn (restricted G A D (cycle b c L R)) A y ≤
      lackIn F A y + lackIn F A (L y) + lackIn F A (R y) := by
  let M (t : V) := A.filter fun x => ¬F.Adj t x
  have inc : (A.filter (fun x => ¬(restricted G A D (cycle b c L R)).Adj y x)) ⊆
      M y ∪ M (L y) ∪ M (R y) := by
    intro x m
    obtain ⟨hx,no⟩ := mem_filter.mp m
    by_cases n : F.Adj (R y) x
    · apply mem_union_left
      by_cases p : F.Adj (L y) x
      · apply mem_union_left
        refine mem_filter.mpr ⟨hx,?_⟩
        intro e
        apply no
        refine ⟨le e,fun _ k => ((h.groups le).notin hx k).elim,?_⟩
        intro _ _ z hz
        simp only [cycle,mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl
        · exact le (h.triangle.rows _ hx).1.symm
        · exact le (h.triangle.rows _ hx).2.symm
        · exact le p.symm
        · exact le e.symm
        · exact le n.symm
      exact mem_union_right _ (mem_filter.mpr ⟨hx,p⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,n⟩)
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

variable [Fintype V]

theorem Shared.joint (h : Shared G F a b c A D L R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (stable : MaxStable G A U) (adm : Admissible G a A U 1 1 i) :
    (∑ y ∈ D, (i - (lackIn F A y + lackIn F A (L y) + lackIn F A (R y)))) ≤
      i - (A \ U).card := by
  obtain ⟨_,bin⟩ := Anchors.binary (B := ∅) h.triangle crit le nar
  obtain ⟨_,k⟩ := stable.matching bin
  have cost := (h.groups le).deficit crit adm k (h.quiet crit le nar)
  refine (sum_le_sum ?_).trans cost
  intro y m
  exact Nat.sub_le_sub_left (h.missing le m) _

theorem Shared.total (h : Shared G F a b c A D L R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (stable : MaxStable G A U) (adm : Admissible G a A U 1 1 i) :
    D.card * i ≤ holes F D A + (∑ y ∈ D, lackIn F A (L y)) +
      (∑ y ∈ D, lackIn F A (R y)) + (i - (A \ U).card) := by
  let m (y : V) := lackIn F A y + lackIn F A (L y) + lackIn F A (R y)
  have one (y) (_ : y ∈ D) : i ≤ m y + (i - m y) := by omega
  have s := sum_le_sum one
  rw [sum_const,smul_eq_mul,sum_add_distrib] at s
  have upper : ∑ y ∈ D, (i - m y) ≤ i - (A \ U).card := h.joint crit le nar stable adm
  have eq : ∑ y ∈ D, m y = holes F D A + (∑ y ∈ D, lackIn F A (L y)) +
      (∑ y ∈ D, lackIn F A (R y)) := by
    simp only [m,holes,sum_add_distrib]
  rw [eq] at s
  exact s.trans (Nat.add_le_add_left upper _)

theorem Shared.matched (h : Shared G F a b c A D L R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (stable : MaxStable G A U) (adm : Admissible G a A U 1 1 i)
    (linj : Set.InjOn L (↑D : Set V)) (rinj : Set.InjOn R (↑D : Set V)) :
    D.card * i ≤ holes F D A + holes F (D.image L) A + holes F (D.image R) A +
      (i - (A \ U).card) := by
  unfold holes
  rw [sum_image linj,sum_image rinj]
  exact h.total crit le nar stable adm

end Erdos917.Budget
