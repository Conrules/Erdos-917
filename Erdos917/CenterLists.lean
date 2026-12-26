import Erdos917.MarkedEdges
import Erdos917.CoupledCost
import Mathlib.Logic.Equiv.Fintype

/-!
# One extra color per vertex for deletions at a retained center

Normalize the four anchor colors simultaneously. At a retained neighbor
the only extra color is the center color, used on the deleted target.
At a non-neighbor the extra color is the unused fifth color. The lists
of missing labels are nonempty even when just two centers are retained.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {k : Fin 4} {x p : V} {f : V → Fin 5}

theorem FourFrame.visible_label (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hk : Center F v k) (p : V) :
    (labels F v p).Nonempty := by
  obtain ⟨l,ne,hl⟩ := r.choose k
  by_contra no
  have seen (i) : F.Adj (v i) p := by_contra fun bad => no ⟨i,mem_labels.mpr bad⟩
  have out : p ∉ Set.range v := by
    rintro ⟨i,rfl⟩
    exact (seen i).ne rfl
  obtain ⟨f,g,h⟩ := r.list_map crit pair le hk hl ne.symm
  obtain ⟨i,hi,_⟩ := h.list p out (Or.inl (seen k))
  exact no ⟨i,hi⟩

noncomputable def centerList (F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) (p : V) :
    Finset (Fin 5) :=
  insert (if F.Adj (v k) p then k.castSucc else Fin.last 4)
    ((labels F v p).image Fin.castSucc)

theorem normalize_four (r : FourFrame G F v) (hx : x ∉ Set.range v)
    (hf : ProperOff G (v k) x f) :
    ∃ g : V → Fin 5, ProperOff G (v k) x g ∧ ∀ i, g (v i) = i.castSucc := by
  obtain ⟨σ,e⟩ := Equiv.Perm.exists_extending_pair (f ∘ v) Fin.castSucc
    (r.anchor_colors hx hf) (fun i j eq => by simpa using eq)
  exact ⟨σ ∘ f,fun _ _ edge eq => hf edge (σ.injective eq),e⟩

theorem FourFrame.center_mem (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (hk : Center F v k)
    (hx : x ∉ Set.range v) (edge : F.Adj (v k) x) (hf : ProperOff G (v k) x f)
    (normal : ∀ i, f (v i) = i.castSucc) (p : V) :
    f p ∈ centerList F v k p := by
  unfold centerList
  rw [mem_insert]
  by_cases px : p = x
  · subst p
    exact Or.inl (by rw [if_pos edge,← hf.conflict crit.obstructed,normal])
  have includeAnchor (i : Fin 4) (eq : f p = f (v i)) :
      f p ∈ (labels F v p).image Fin.castSucc := by
    refine mem_image.mpr ⟨i,mem_labels.mpr ?_,(normal i).symm.trans eq.symm⟩
    intro seen
    have ix : v i ≠ x := fun e => hx ⟨i,e⟩
    rcases Sym2.eq_iff.mp (hf (le seen) eq.symm) with h | h
    · exact px h.2
    · exact ix h.1
  by_cases kp : F.Adj (v k) p
  · obtain ⟨j,_,eq⟩ := r.palette nar le hk hx edge hf kp px
    exact Or.inr (includeAnchor j eq)
  rw [if_neg kp]
  have cases (c : Fin 5) : c = Fin.last 4 ∨ ∃ i : Fin 4, c = i.castSucc := by
    revert c
    decide
  rcases cases (f p) with eq | ⟨i,eq⟩
  · exact Or.inl eq
  · exact Or.inr (includeAnchor i (eq.trans (normal i).symm))


variable [Fintype V]

theorem FourFrame.marked_degree (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hk : Center F v k) :
    2 * Fintype.card V ≤ (∑ i, lack F (v i)) + lack F (v k) + 6 := by
  let A := outNbr F (v k) \ univ.image v
  have edge (x : V) (hx : x ∈ A) : F.Adj (v k) x := (mem_outNbr F).mp (mem_sdiff.mp hx).1
  have mark : A.card ≤ 2 + ∑ p, ((centerList F v k p).card - 2) := by
    apply marked_edges crit.obstructed A (fun x hx => le (edge x hx)) _ k.castSucc
    intro x hx
    have out : x ∉ Set.range v := by
      rintro ⟨i,rfl⟩
      exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le (edge x hx)))
    obtain ⟨g,hg,norm⟩ := normalize_four r out hf
    exact ⟨g,hg,norm k,r.center_mem crit pair.narrow le hk out (edge x hx) hg norm⟩
  have count : (∑ p, ((centerList F v k p).card - 2)) + Fintype.card V ≤
      ∑ i, lack F (v i) := by
    rw [← label_total,show Fintype.card V = ∑ _ : V, (1 : ℕ) by simp,← sum_add_distrib]
    apply sum_le_sum
    intro p _
    have pos := card_pos.mpr (r.visible_label crit pair le hk p)
    have bound : (centerList F v k p).card ≤ (labels F v p).card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    omega
  have raw : (outNbr F (v k)).card ≤ A.card + (univ.image v).card :=
    card_le_card_sdiff_add_card
  have four : (univ.image v).card ≤ 4 := card_image_le.trans (by simp)
  have n := out_lack F (v k)
  omega

end Erdos917
