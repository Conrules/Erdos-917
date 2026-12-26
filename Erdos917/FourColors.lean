import Erdos917.Coupled
import Erdos917.Cells

/-!
# Four available colors after deletion of an anchor edge

Two different colors are omitted at the two ends. Use these
as representatives of the two deleted labels. The other two
representatives are the unchanged anchor colors.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V} {k l : Fin 4}

structure Representatives (F : SimpleGraph V) (v : Fin 4 → V) (k l : Fin 4)
    (f : V → Fin 5) (g : Fin 4 → Fin 5) : Prop where
  left : Omits F (v k) (v l) f (g k)
  right : Omits F (v l) (v k) f (g l)
  other : ∀ i, i ≠ k → i ≠ l → g i = f (v i)
  all : ∀ d, d ≠ f (v k) → ∃ i, g i = d

theorem FourFrame.representatives (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (hk : Center F v k) (hl : Center F v l) (ne : k ≠ l)
    {f : V → Fin 5} (h : ProperOff G (v k) (v l) f) :
    ∃ g, Representatives F v k l f g := by
  have same := h.conflict crit.obstructed
  obtain ⟨a,b,ab,ha,hb⟩ := pair.different _ _ (hk l ne) (r.not_two hk) (r.not_two hl) f h
  let g (i : Fin 4) := if i = k then a else if i = l then b else f (v i)
  have gk : g k = a := by simp [g]
  have gl : g l = b := by simp [g,ne.symm]
  have other (i) (ik : i ≠ k) (il : i ≠ l) : g i = f (v i) := by simp [g,ik,il]
  have notA (i) (ik : i ≠ k) : g i ≠ a := by
    by_cases il : i = l
    · subst i
      rw [gl]
      exact ab.symm
    rw [other i ik il]
    exact ha.2 _ (hk i ik.symm) (fun e => il (r.inj e))
  have notB (i) (il : i ≠ l) : g i ≠ b := by
    by_cases ik : i = k
    · subst i
      rw [gk]
      exact ab
    rw [other i ik il]
    exact hb.2 _ (hl i il.symm) (fun e => ik (r.inj e))
  have inj : Function.Injective g := by
    intro i j eq
    by_contra nij
    by_cases ik : i = k
    · subst i
      exact notA _ (Ne.symm nij) (eq.symm.trans gk)
    by_cases jk : j = k
    · subst j
      exact notA _ ik (eq.trans gk)
    by_cases il : i = l
    · subst i
      exact notB _ (Ne.symm nij) (eq.symm.trans gl)
    by_cases jl : j = l
    · subst j
      exact notB _ il (eq.trans gl)
    rw [other i ik il,other j jk jl] at eq
    exact h.validAt ⟨fun e => ik (r.inj e),fun e => il (r.inj e)⟩ (r.clique i j nij) eq
  have off : f (v k) ∉ univ.image g := by
    intro mem
    obtain ⟨i,_,eq⟩ := mem_image.mp mem
    by_cases ik : i = k
    · subst i
      exact ha.1 (gk.symm.trans eq)
    by_cases il : i = l
    · subst i
      exact hb.1 (gl.symm.trans (eq.trans same))
    rw [other i ik il] at eq
    exact h.validAt ⟨fun e => ik (r.inj e),fun e => il (r.inj e)⟩ (r.clique i k ik) eq
  have full : insert (f (v k)) (univ.image g) = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem off,card_image_of_injective _ inj,card_univ,
      Fintype.card_fin,Fintype.card_fin]
  refine ⟨g,by rwa [gk],by rwa [gl],other,?_⟩
  intro d diff
  have mem : d ∈ insert (f (v k)) (univ.image g) := by rw [full]; exact mem_univ _
  obtain ⟨i,_,eq⟩ := mem_image.mp ((mem_insert.mp mem).resolve_left diff)
  exact ⟨i,eq⟩

end Erdos917
