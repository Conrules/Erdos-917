import Erdos917.ShiftedShore

/-!
# Paying the degrees of the retained cover

Take a maximum independent set for the retained graph. Its
complement is no larger than the original cover. Each retained
cover vertex is matched to a distinct observer, so the sum of
the observers' excesses is bounded by the full shore excess.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V}

theorem MaxStable.arc_bound (h : MaxStable F A I) :
    internalArcs F A ≤ 2 * ∑ x ∈ A \ I, ((A.filter (F.Adj x)).card : ℝ) := by
  let w (x : V) : ℝ := if x ∈ I then 0 else 1
  have e : (∑ x ∈ A, ∑ y ∈ A.filter (F.Adj x), (1 : ℝ)) ≤
      ∑ x ∈ A, ∑ y ∈ A.filter (F.Adj x), (w x + w y) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
    have ne := (mem_filter.mp hy).2
    unfold w
    split_ifs with hx hi
    · exact (h.ind x hx y hi ne).elim
    all_goals norm_num
  simp only [sum_add_distrib] at e
  rw [← sum_internal_reverse F A w] at e
  have eq : (∑ x ∈ A, ∑ _ ∈ A.filter (F.Adj x), w x) =
      ∑ x ∈ A \ I, ((A.filter (F.Adj x)).card : ℝ) := by
    rw [show A \ I = A.filter (fun x => x ∉ I) by ext; simp,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases m : x ∈ I <;> simp [w,m]
  rw [eq] at e
  simpa only [sum_const,nsmul_eq_mul,mul_one,internal_degree_sum,two_mul] using e

variable [Fintype V]

theorem MaxStable.match_charge (h : MaxStable F A I)
    (bin : ∃ g, BinaryOn F A g) (r : ℝ) (small : ∀ x ∈ A, r ≤ cost F 4 x)
    (cap : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → 2 * ((A.filter (F.Adj x)).card : ℝ) ≤ cost F 4 y) :
    internalArcs F A ≤ (A \ I).card * r + extraCost F A r := by
  obtain ⟨g,hg⟩ := bin
  obtain ⟨f,matchI⟩ := h.matching hg
  have less := sum_le_sum (s := A \ I) fun x hx => cap x (mem_sdiff.mp hx).1 _
    (h.sub (matchI.mate x hx)) (matchI.edge x hx)
  rw [← mul_sum] at less
  have sub : (A \ I).image f ⊆ A := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact h.sub (matchI.mate _ hx)
  have pay : extraCost F ((A \ I).image f) r ≤ extraCost F A r :=
    sum_le_sum_of_subset_of_nonneg sub fun x hx _ => sub_nonneg.mpr (small x hx)
  rw [extraCost_eq,card_image_iff.mpr matchI.inj,sum_image matchI.inj] at pay
  linarith only [h.arc_bound,less,pay]

theorem ShoreData.arc_cover {a b c : V} {m i q : ℕ}
    (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (big : 3 ≤ (shore F a b c).card) :
    internalArcs F (shore F a b c) ≤
      m * cost F 4 a + extraCost F (shore F a b c) (cost F 4 a) := by
  let A := shore F a b c
  obtain ⟨U,hU,size⟩ := s.exactCover big
  obtain ⟨I,hI⟩ := maxStable_exists F A
  obtain ⟨g,hg⟩ := (shore_anchors t.ab t.ac t.bc).binary crit le nar
  have bin : BinaryOn F A g :=
    ⟨hg.list,fun x hx y hy e => hg.proper _ hx _ hy (le e)⟩
  have bound := hI.match_charge ⟨g,bin⟩ _ minimum (fun _ hx _ hy e =>
    t.neighbor_cap crit nar le hx hy e)
  have cnt := hI.best U hU.sub fun x hx y hy e => hU.ind _ hx _ hy (le e)
  have fit : (A \ I).card ≤ m := by
    have first := card_sdiff_add_card_eq_card hI.sub
    have second := card_sdiff_add_card_eq_card hU.sub
    unfold A at *
    omega
  exact bound.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fit) (cost_pos F (by norm_num) a).le) _)

end Erdos917
