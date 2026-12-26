import Erdos917.Lock

/-!
# How often a second witness can be used

For a fixed forced color j, a locked vertex is visible from
two centers, both different from j. If a witness is private at
three different centers, the three private targets must coincide,
which would require a single target to be visible three times.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {j k : Fin 4} {p q : V}

noncomputable def visible (F : SimpleGraph V) (v : Fin 4 → V) (p : V) :=
  univ.filter fun k => F.Adj (v k) p

omit [Fintype V] in
@[simp] theorem mem_visible : k ∈ visible F v p ↔ F.Adj (v k) p := by simp [visible]

theorem Locked.visible_two (h : Locked G F v j p) : (visible F v p).card = 2 := by
  have eq : (visible F v p).card + (labels F v p).card = 4 := by
    unfold visible labels
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  have := h.two
  omega

theorem Locked.different (h : Locked G F v j p) (hit : F.Adj (v k) p) : k ≠ j :=
  fun e => mem_labels.mp h.miss (e ▸ hit)

/-- The centers for which q has exactly one visible locked neighbor
with forced color j. -/
noncomputable def ports (G F : SimpleGraph V) (v : Fin 4 → V) (j : Fin 4) (q : V) :=
  univ.filter fun k => ∃ p, Locked G F v j p ∧ F.Adj (v k) p ∧ G.Adj p q ∧
    ∀ w, Locked G F v j w → F.Adj (v k) w → G.Adj w q → w = p

theorem ports_bound (G F : SimpleGraph V) (v : Fin 4 → V) (j : Fin 4) (q : V) :
    (ports G F v j q).card ≤ 2 := by
  rcases (ports G F v j q).eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · simp [empty]
  obtain ⟨p,hp,ap,pq,ua⟩ := (mem_filter.mp ha).2
  by_cases sub : ports G F v j q ⊆ visible F v p
  · exact (card_le_card sub).trans_eq hp.visible_two
  obtain ⟨b,hb,off⟩ := Finset.not_subset.mp sub
  obtain ⟨w,hw,bw,wq,ub⟩ := (mem_filter.mp hb).2
  have ne : w ≠ p := fun e => off (mem_visible.mpr (e ▸ bw))
  have aw : ¬F.Adj (v a) w := fun e => ne (ua _ hw e wq)
  have lp := other_label (show b ∈ labels F v p from mem_labels.mpr (mt mem_visible.mpr off))
    hp.miss (hw.different bw) hp.two
  have lw := other_label (show a ∈ labels F v w from mem_labels.mpr aw)
    hw.miss (hp.different ap) hw.two
  have incl : ports G F v j q ⊆ {a,b} := by
    intro k hk
    obtain ⟨z,hz,kz,_,uk⟩ := (mem_filter.mp hk).2
    have kj := hz.different kz
    by_contra h
    have ka : k ≠ a := fun e => h (by simp [e])
    have kb : k ≠ b := fun e => h (by simp [e])
    exact ne ((uk _ hw (label_hit lw ka kj) wq).trans
      (uk _ hp (label_hit lp kb kj) pq).symm)
  exact (card_le_card incl).trans card_le_two

end Erdos917
