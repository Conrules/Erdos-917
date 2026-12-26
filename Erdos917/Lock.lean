import Erdos917.FrameDegree

/-!
# Vertices with two missing labels

Suppose p misses precisely anchors i and j, and sees a member of
the single-label cell for i. In deletions centered at a neighbor
of p, the color of p is then forced to be j, provided the target
is neither p nor the chosen witness. A cell of size three lets us
avoid two witnesses simultaneously.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {i j k : Fin 4} {x y p q : V} {f : V → Fin 5}

def Locked (G F : SimpleGraph V) (v : Fin 4 → V) (j : Fin 4) (p : V) : Prop :=
  ∃ i, i ≠ j ∧ labels F v p = {i,j} ∧ i ∈ serves G F v p

theorem Locked.two (h : Locked G F v j p) : (labels F v p).card = 2 := by
  obtain ⟨i,ne,e,_⟩ := h
  rw [e,card_pair ne]

theorem Locked.miss (h : Locked G F v j p) : j ∈ labels F v p := by
  obtain ⟨i,_,e,_⟩ := h
  simp [e]

theorem Locked.out (h : Locked G F v j p) (all : ∀ k, Center F v k) :
    p ∉ Set.range v := by
  rintro ⟨i,rfl⟩
  have sub : labels F v (v i) ⊆ {i} := by
    intro a ha
    exact mem_singleton.mpr (by_contra fun ne => mem_labels.mp ha (all a i ne))
  have le := card_le_card sub
  rw [h.two,card_singleton] at le
  omega

theorem Locked.apart (h : Locked G F v j p) (hx : x ∈ cell F v i) : p ≠ x := by
  rintro rfl
  have eq := h.two
  rw [(mem_cell.mp hx).2,card_singleton] at eq
  omega

omit [Fintype V] in
theorem other_label {i j : Fin 4} (hi : i ∈ labels F v p)
    (hj : j ∈ labels F v p) (ne : i ≠ j) (two : (labels F v p).card = 2) :
    labels F v p = {i,j} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [two,card_pair ne])

omit [Fintype V] in
theorem label_hit {i j : Fin 4} (hp : labels F v p = {i,j}) (ki : k ≠ i) (kj : k ≠ j) :
    F.Adj (v k) p := by
  by_contra miss
  have m : k ∈ labels F v p := mem_labels.mpr miss
  simp [hp,ki,kj] at m

theorem other_center (i j a : Fin 4) : ∃ k, k ≠ i ∧ k ≠ j ∧ k ≠ a := by
  by_contra! bad
  have sub : (univ : Finset (Fin 4)) ⊆ {i,j,a} := by
    intro k _
    by_cases ki : k = i
    · simp [ki]
    by_cases kj : k = j
    · simp [kj]
    simp [bad k ki kj]
  have le := (card_le_card sub).trans card_le_three
  simp at le

omit [Fintype V] in
theorem leftover {S : Finset V} (big : 3 ≤ S.card) (u w : V) :
    ∃ x ∈ S, x ≠ u ∧ x ≠ w := by
  by_contra! bad
  have sub : S ⊆ {u,w} := by
    intro z hz
    by_cases zu : z = u
    · simp [zu]
    simp [bad z hz zu]
  have le := (card_le_card sub).trans card_le_two
  omega

theorem FourFrame.lock_color (r : FourFrame G F v)
    (nar : Narrow G F) (le : F ≤ G) (hk : Center F v k)
    (hx : x ∉ Set.range v) (edge : F.Adj (v k) x) (hf : ProperOff G (v k) x f)
    (ep : F.Adj (v k) p) (px : p ≠ x) (list : labels F v p = {i,j})
    (hy : y ∈ cell F v i) (yp : G.Adj y p) (yx : y ≠ x) :
    f p = f (v j) := by
  have ki : k ≠ i := by
    rintro rfl
    exact (mem_labels.mp (show k ∈ labels F v p by simp [list])) ep
  have yi := r.fixed nar le hk hx edge hf ki (fun _ h => cell_sees hy h) yx
  have ok := And.intro ep.ne.symm px
  obtain ⟨a,_,eq⟩ := r.palette nar le hk hx edge hf ep px
  have mem : a ∈ labels F v p := mem_labels.mpr fun ap => hf.validAt ok (le ap.symm) eq
  rw [list,mem_insert,mem_singleton] at mem
  rcases mem with h | h
  · subst a
    exact (hf.validAt ok yp.symm (eq.trans yi.symm)).elim
  · exact h ▸ eq

theorem FourFrame.lock_other (r : FourFrame G F v)
    (nar : Narrow G F) (le : F ≤ G) (hk : Center F v k)
    (hx : x ∉ Set.range v) (two : (labels F v x).card = 2)
    (edge : F.Adj (v k) x) (hf : ProperOff G (v k) x f)
    (hp : Locked G F v j p) (ep : F.Adj (v k) p) (px : p ≠ x) :
    f p = f (v j) := by
  obtain ⟨i,_,eq,mem⟩ := hp
  obtain ⟨_,_,y,hy,yp⟩ := mem_filter.mp mem
  refine r.lock_color nar le hk hx edge hf ep px eq hy yp ?_
  rintro rfl
  rw [(mem_cell.mp hy).2,card_singleton] at two
  omega

end Erdos917
