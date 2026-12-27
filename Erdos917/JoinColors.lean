import Erdos917.Core
import Erdos917.ArcCount

/-!
# Complete joins of two three-critical graphs

For a deleted cross edge the two endpoints share a fifth color.
All other vertices on each side use a separate pair of colors.
-/

namespace Erdos917.Construction
open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def acrossJoin (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => H.Adj x y
    | _, _ => True
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact (show G.Adj x y from h).symm
    · trivial
    · trivial
    exact (show H.Adj x y from h).symm
  loopless := by
    constructor
    rintro (x|x)
    · exact G.loopless.irrefl x
    exact H.loopless.irrefl x

theorem three_used [Fintype V] (h : ¬ G.Colorable 2) (f : V → Fin 5)
    (proper : ∀ x y, G.Adj x y → f x ≠ f y) : 3 ≤ (univ.image f).card := by
  let S := univ.image f
  let paint : G.Coloring S := Coloring.mk (fun x => ⟨f x,mem_image_of_mem f (mem_univ x)⟩)
    (fun {x y} e eq => proper x y e (congrArg Subtype.val eq))
  have w := paint.colorable
  rw [Fintype.card_coe] at w
  by_contra! small
  exact h (w.mono (show S.card ≤ 2 by unfold S; omega))

theorem join_obstruction [Fintype V] [Fintype W] (g : ¬G.Colorable 2) (h : ¬H.Colorable 2) :
    ¬ (acrossJoin G H).Colorable 5 := by
  rintro ⟨c⟩
  let f (x : V) := c (.inl x)
  let k (y : W) := c (.inr y)
  have l := three_used g f (fun _ _ e => c.valid e)
  have r := three_used h k (fun _ _ e => c.valid e)
  have sep : Disjoint (univ.image f) (univ.image k) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,eq⟩ := mem_image.mp hj
    exact c.valid (show (acrossJoin G H).Adj (.inr y) (.inl x) from trivial) eq
  have bound := card_le_univ (univ.image f ∪ univ.image k)
  rw [card_union_of_disjoint sep,Fintype.card_fin] at bound
  omega

theorem avoid_one (g : EdgeCritical G 2) (live : ∀ v, ∃ w, G.Adj v w) (x : V) :
    ∃ f : V → Fin 2, ∀ u v, u ≠ x → v ≠ x → G.Adj u v → f u ≠ f v := by
  obtain ⟨w,e⟩ := live x
  obtain ⟨f,h⟩ := colorable_delete_iff.mp (g.erase e)
  refine ⟨f,?_⟩
  intro u v ux vx uv same
  rcases Sym2.eq_iff.mp (h uv same) with he | he
  · exact ux he.1
  exact vx he.2

theorem cross_erase (g : EdgeCritical G 2) (h : EdgeCritical H 2)
    (lg : ∀ v, ∃ w, G.Adj v w) (lh : ∀ v, ∃ w, H.Adj v w) (x : V) (y : W) :
    ∃ f : V ⊕ W → Fin 5, ProperOff (acrossJoin G H) (.inl x) (.inr y) f := by
  obtain ⟨f,hf⟩ := avoid_one g lg x
  obtain ⟨k,hk⟩ := avoid_one h lh y
  let left (u : V) : Fin 5 := if u = x then 4 else ⟨(f u).val,by omega⟩
  let right (v : W) : Fin 5 := if v = y then 4 else ⟨(k v).val+2,by omega⟩
  have l (u v) (e : G.Adj u v) (eq : left u = left v) : False := by
    by_cases a : u = x
    · have b : v ≠ x := by rw [← a]; exact e.ne.symm
      simp only [left,if_pos a,if_neg b] at eq
      simp only [Fin.ext_iff,show (4 : Fin 5).val = 4 from rfl] at eq
      omega
    by_cases b : v = x
    · simp only [left,if_neg a,if_pos b] at eq
      simp only [Fin.ext_iff,show (4 : Fin 5).val = 4 from rfl] at eq
      omega
    simp only [left,if_neg a,if_neg b] at eq
    exact hf u v a b e (Fin.ext (congrArg (@Fin.val 5) eq))
  have r (u v) (e : H.Adj u v) (eq : right u = right v) : False := by
    by_cases a : u = y
    · have b : v ≠ y := by rw [← a]; exact e.ne.symm
      simp only [right,if_pos a,if_neg b] at eq
      simp only [Fin.ext_iff,show (4 : Fin 5).val = 4 from rfl] at eq
      omega
    by_cases b : v = y
    · simp only [right,if_neg a,if_pos b] at eq
      simp only [Fin.ext_iff,show (4 : Fin 5).val = 4 from rfl] at eq
      omega
    simp only [right,if_neg a,if_neg b] at eq
    exact hk u v a b e (Fin.ext (Nat.add_right_cancel (congrArg (@Fin.val 5) eq)))
  have cross (u v) (eq : left u = right v) : u = x ∧ v = y := by
    unfold left right at eq
    split at eq <;> split at eq
    · exact ⟨by assumption,by assumption⟩
    all_goals
      simp only [Fin.ext_iff,show (4 : Fin 5).val = 4 from rfl] at eq
      omega
  refine ⟨Sum.elim left right,?_⟩
  rintro (u|u) (v|v) e eq
  · exact (l u v e eq).elim
  · obtain ⟨rfl,rfl⟩ := cross u v eq
    rfl
  · obtain ⟨rfl,rfl⟩ := cross v u eq.symm
    exact Sym2.eq_swap
  exact (r u v e eq).elim

end Erdos917.Construction