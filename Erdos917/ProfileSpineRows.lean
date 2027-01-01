import Erdos917.ProfileSpineColors

/-!
# The exceptional row sets including the omitted common neighbor
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem Spine.few_rows (a : Spine G B C y b ℓ w)
    (s : Probe G A B C O R q β r d) (ok : WideReady G A (B ∪ C) R r k)
    (pr : p ∈ R) (yp : G.Adj y p) (zp : G.Adj z p) (zb : G.Adj z b) (zc : z ∈ C)
    (cap : ℓ+3 ≤ k) (hi : i ≤ ℓ+1) :
    (exceptRows G A p (ℓ+1) (extendLine w ℓ z) i).card ≤ r := by
  by_contra! big
  let g := extendLine w ℓ z
  have ax : exceptRows G A p (ℓ+1) g i ⊆ A := (filter_subset _ _).trans hits_sub
  have it : g i ∈ B ∪ C := by
    simp only [g,extendLine]
    split
    · exact a.inside i
    · exact mem_union_right _ zc
  have size := (fixedList_size g (ℓ+1) p).trans cap
  obtain ⟨x,xm,v,f,c,test,two⟩ := ok.force_T s.parts s.crit (a.long_sub s pr zc)
    size ax big it (fixedList_mem g p hi)
  obtain ⟨xp,nearby⟩ := mem_filter.mp xm
  have px := (hits_iff.mp xp).2.symm
  apply a.no_cycle s.parts c yp zp zb ((test p (mem_insert_self _ _)).1 px)
  intro j hj
  by_cases eq : j = i
  · exact .inr (eq.symm ▸ two)
  · exact (test _ (fixedList_mem g p hj)).1 (nearby j hj eq).symm

theorem View.shared_color (c : View G A B C r x z f)
    (sum : (A.card:ℝ)+r < ((hits G A z).card:ℝ)+(hits G A p).card)
    (pz : G.Adj p z) (k : Follows G x z f p) : f p = 2 := by
  have big : Fintype.card A + r < (near G A z).card+(near G A p).card := by
    rw [Fintype.card_coe,near_hits,near_hits]
    exact_mod_cast sum
  obtain ⟨v,vm,_,good⟩ := shared (R := fun a : A => f a.val ≠ 0) c.first big
  exact (k.2 pz).resolve_left (c.no_other (by rw [c.conflict]; decide)
    (near_iff.mp vm).symm (not_not.mp good))

/-- The target now uses z itself. The test only asks about the fixed
prefix and p. It also works for rows not adjacent to p. -/
theorem Spine.full_row (a : Spine G B C y b ℓ w) (s : Probe G A B C O R q β r d)
    (yp : G.Adj y p) (zp : G.Adj z p) (zb : G.Adj z b) (zc : z ∈ C)
    (high : A.card*(1-β) ≤ ((hits G A p).card:ℝ)) (xa : x ∈ A)
    (all : ∀ i ≤ ℓ+1, G.Adj x (extendLine w ℓ z i)) :
    Fails G r (fixedList w ℓ p) x z := by
  have xz : G.Adj x z := by
    simpa only [extendLine,if_neg (by omega : ¬ℓ+1 ≤ ℓ)] using all (ℓ+1) le_rfl
  refine ⟨xz,?_⟩
  rintro ⟨f,c,test⟩
  have view := s.parts.flip.in_view s.crit xa zc c
  have mass : (A.card:ℝ)+r < ((hits G A z).card:ℝ)+(hits G A p).card := by
    linarith only [high,s.parts.flip.BA_degree zc]
  have hp := view.shared_color mass zp.symm (test p (mem_insert_self _ _))
  have hb := view.center_color s.parts.flip zc a.endB zb.symm
    (test _ (a.last ▸ fixedList_mem w p (le_refl ℓ)))
  have same := a.ends_same s.parts c (fun i hi => by
    have xi : G.Adj x (w i) := by
      simpa only [extendLine,if_pos hi] using all i (by omega)
    exact (test _ (fixedList_mem w p hi)).1 xi.symm)
  exact view.no_other (by rw [view.conflict]; decide) yp hp (same.trans hb)

end Erdos917.Profile
