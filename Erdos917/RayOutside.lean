import Erdos917.RayCost

/-!
# Outside vertex covers for deletions at a four-clique
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

def Outside (F : SimpleGraph V) (a x : V) : Prop := x ≠ a ∧ ¬F.Adj a x

/-- A disjoint family of edges, with both ends outside the retained
neighborhood and different from its center. -/
structure Family (G F : SimpleGraph V) (a : V) {ι : Type*} (L R : ι → V) : Prop where
  first : Function.Injective L
  second : Function.Injective R
  separate : ∀ i j, L i ≠ R j
  edge : ∀ i, G.Adj (L i) (R i)
  left : ∀ i, Outside F a (L i)
  right : ∀ i, Outside F a (R i)

variable {ι : Type*} {L M : ι → V}

theorem Family.cover [Fintype ι] (b : Family G F a L M) (W : Finset V)
    (hit : ∀ i, L i ∈ W ∨ M i ∈ W) : Fintype.card ι ≤ W.card := by
  let j (i : ι) := if L i ∈ W then L i else M i
  have mem (i) : j i ∈ W := by
    unfold j
    split
    · assumption
    next ne => exact (hit i).resolve_left ne
  have inj : Function.Injective j := by
    intro i k eq
    unfold j at eq
    split at eq <;> split at eq
    · exact b.first eq
    · exact (b.separate _ _ eq).elim
    · exact (b.separate _ _ eq.symm).elim
    · exact b.second eq
  have h := card_le_card (show univ.image j ⊆ W from
    fun _ m => by obtain ⟨i,_,rfl⟩ := mem_image.mp m; exact mem i)
  rwa [card_image_of_injective _ inj,card_univ] at h

theorem Paint.spare (s : Star G F v k) (h : Paint G v k u f)
    (_ed : F.Adj (v k) u) (miss : Outside F (v k) x)
    (xu : G.Adj x u) (nm : ¬Main f k x) :
    f x = Fin.last 4 := by
  have cases (c : Fin 5) : c = Fin.last 4 ∨ ∃ i : Fin 4, c = i.castSucc := by
    revert c
    decide
  obtain yes|⟨i,eq⟩ := cases (f x)
  · exact yes
  by_cases ne : i = k
  · subst i
    have diff := h.proper.validAt ⟨miss.1,xu.ne⟩ xu
    exact False.elim (diff (eq.trans ((h.norm _).symm.trans (h.proper.conflict s.crit.obstructed))))
  · exact False.elim (nm ⟨i,ne,eq⟩)

variable [Fintype V]

/-- The exterior main-color vertices cover every outside edge with
both ends adjacent to the deleted target in the original graph. -/
theorem Star.cover (s : Star G F v k) (h : Paint G v k u f)
    (ed : F.Adj (v k) u) (mx : Outside F (v k) x) (my : Outside F (v k) y)
    (xy : G.Adj x y) (xu : G.Adj x u) (yu : G.Adj y u) :
    x ∈ exterior F v k f ∨ y ∈ exterior F v k f := by
  by_cases a : Main f k x
  · exact Or.inl (mem_exterior.mpr ⟨mx.2,a⟩)
  by_cases b : Main f k y
  · exact Or.inr (mem_exterior.mpr ⟨my.2,b⟩)
  have ax := h.spare s ed mx xu a
  have by' := h.spare s ed my yu b
  exact (h.proper.validAt ⟨mx.1,xu.ne⟩ xy (ax.trans by'.symm)).elim

noncomputable def commonMiss (G F : SimpleGraph V) (a u : V) :=
  univ.filter fun z => Outside F a z ∧ ¬G.Adj z u

theorem Star.cover_miss (s : Star G F v k) (h : Paint G v k u f)
    (ed : F.Adj (v k) u) (mx : Outside F (v k) x) (my : Outside F (v k) y)
    (xy : G.Adj x y) :
    x ∈ exterior F v k f ∪ commonMiss G F (v k) u ∨
    y ∈ exterior F v k f ∪ commonMiss G F (v k) u := by
  by_cases xu : G.Adj x u
  · by_cases yu : G.Adj y u
    · exact (s.cover h ed mx my xy xu yu).imp (mem_union_left _) (mem_union_left _)
    · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,my,yu⟩))
  · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mx,xu⟩))

end Erdos917.Ray
