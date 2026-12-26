import Erdos917.ShoreData

/-!
# Two directional lower bounds on a pair of shores

We keep the size of the cover in one shore and the actual
allowance for inactive rows in the other. Swapping the two shores
gives a separate inequality for the same count of missing pairs.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {A B : Finset V}
    {m i q l j t : ℕ}

theorem AnchorTriple.data (h : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    ∃ m i q, ShoreData G F a (shore F a b c) m i q :=
  shore_data_exists G F _ _ le
    (fun _ hx => (mem_absent F).mpr ((mem_shore F).mp hx).2.1)
    ((shore_anchors h.ab h.ac h.bc).binary crit le nar)

theorem ShoreData.quiet_lower (h : ShoreData G F a A m i q)
    (an : Anchors F a b c A B) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    q ≤ (quiet G A B).card := by
  have pay := h.targets (activeTargets G A B) (filter_subset _ _) (an.target_set crit nar le)
  have eq : (activeTargets G A B).card + (quiet G A B).card = A.card :=
    card_filter_add_card_filter_not (s := A) (SeesEdge G B)
  omega

theorem ShoreData.touch_lower (h : ShoreData G F a (shore F a b c) m i q)
    (an : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    q * (common3 F a b c).card ≤ holes F (shore F a b c) (common3 F a b c) := by
  let A := shore F a b c
  let T := touching F a b c
  let U := common3 F a b c
  have sub : T ⊆ A := filter_subset _ _
  have cnt : T.card + q ≤ A.card := h.targets T sub (an.touch_set crit nar le)
  have diff : q ≤ (A \ T).card := by rw [card_sdiff_of_subset sub]; omega
  have eq : holes F (A \ T) U = (A \ T).card * U.card := by
    apply holes_full
    intro y hy z hz yz
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,z,hz,yz⟩)
  exact (Nat.mul_le_mul_right U.card diff).trans
    (eq.symm.le.trans (holes_mono le_rfl sdiff_subset (Subset.refl U)))

theorem ShoreData.directed (h : ShoreData G F a A m i q) (r : ShoreData G F b B l j t)
    (an : Anchors F a b c A B) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (ma : ∀ z ∈ A, ¬F.Adj a z) (mb : ∀ z ∈ B, ¬F.Adj b z) :
    (i-m)*j + m*t ≤ holes F A B := by
  obtain ⟨U,u,mu,du⟩ := h.reports
  obtain ⟨W,w,mw,dw⟩ := r.reports
  have cover := r.cover
  have jw : j ≤ (B \ W).card + (2 * W.card - lack F b) := by omega
  have pay := an.additive_cover crit le nar ma mb u w
  exact (Nat.add_le_add (Nat.mul_le_mul du jw)
    (Nat.mul_le_mul mu (r.quiet_lower an.reverse crit nar le))).trans
    (pay.trans (holes_mono le (Subset.refl _) (Subset.refl _)))

theorem ShoreData.pair_cost (h : ShoreData G F a A m i q) (r : ShoreData G F b B l j t)
    (an : Anchors F a b c A B) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (ma : ∀ z ∈ A, ¬F.Adj a z) (mb : ∀ z ∈ B, ¬F.Adj b z) :
    (i : ℝ)*j + m*((t : ℝ)-j) ≤ holes F A B ∧
    (i : ℝ)*j + l*((q : ℝ)-i) ≤ holes F A B := by
  have bound : (((i-m : ℕ) : ℝ)*j + m*(t : ℝ)) ≤ holes F A B := by
    exact_mod_cast h.directed r an crit nar le ma mb
  have other : (((j-l : ℕ) : ℝ)*i + l*(q : ℝ)) ≤ holes F B A := by
    exact_mod_cast r.directed h an.reverse crit nar le mb ma
  rw [Nat.cast_sub h.cover] at bound
  rw [Nat.cast_sub r.cover,holes_reverse] at other
  constructor <;> linarith only [bound,other]

end Erdos917
