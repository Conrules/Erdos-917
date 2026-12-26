import Erdos917.ObservedRows
import Erdos917.Bridge

/-!
# Counting edge deletions at one vertex

All colorings are normalized at a common vertex a. The coloring for the
deletion ar is the reference coloring. For each other target x we can
propagate from r to x, since otherwise the two colorings splice into a
proper coloring of the graph.
-/

namespace Erdos917
open Finset Propagation SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {a x r : V} {h f : V → Fin k} {p : V → ℚ}

def switchArc (G : SimpleGraph V) (a : V) (h : V → Fin k)
    (u v : V) (c : Fin k) : Prop :=
  u ≠ a ∧ v ≠ a ∧ G.Adj u v ∧ c = h v

theorem switch_diff (hn : ¬G.Colorable k) (ar : G.Adj a r) (rx : r ≠ x)
    (hh : ProperOff G a r h) (hf : ProperOff G a x f) (same : f a = h a)
    (sol : Solution (fun u v => switchArc G a h u v (f u)) r p) :
    ∀ v, 0 < p v → f v ≠ h v := by
  intro v hv eq
  rcases sol.positive.mp hv with rfl | ⟨u,⟨ua,va,uv,he⟩,_⟩
  · exact hf.validAt ⟨ar.ne',rx⟩ ar.symm
      (eq.trans ((hh.conflict hn).symm.trans same.symm))
  · rcases Sym2.eq_iff.mp (hf uv (he.trans eq.symm)) with e | e
    · exact ua e.1
    · exact va e.2

theorem switch_target (hn : ¬G.Colorable k) (ar : G.Adj a r)
    (hh : ProperOff G a r h) (hf : ProperOff G a x f) (same : f a = h a)
    (sol : Solution (fun u v => switchArc G a h u v (f u)) r p) :
    0 < p x := by
  by_contra hx
  have pa : ¬0 < p a := by
    intro ha
    rcases sol.positive.mp ha with e | ⟨_,⟨_,ne,_⟩,_⟩
    · exact ar.ne e
    · exact ne rfl
  have pr : 0 < p r := sol.positive.mpr (.inl rfl)
  have inside : ∀ u, 0 < p u → ∀ v, G.Adj u v → f u ≠ (if 0 < p v then f v else h v) := by
    intro u pu v uv eq
    have ua : u ≠ a := ne_of_apply_ne p (ne_of_gt (lt_of_le_of_lt (not_lt.mp pa) pu))
    have ux : u ≠ x := ne_of_apply_ne p (ne_of_gt (lt_of_le_of_lt (not_lt.mp hx) pu))
    split at eq
    · exact hf.validAt ⟨ua,ux⟩ uv eq
    next pv =>
      by_cases va : v = a
      · subst v
        exact hf.validAt ⟨ua,ux⟩ uv (eq.trans same.symm)
      · exact pv (sol.positive.mpr (.inr ⟨u,⟨ua,va,uv,eq⟩,pu⟩))
  apply hn
  refine ⟨Coloring.mk (fun v => if 0 < p v then f v else h v) ?_⟩
  intro u v uv eq
  by_cases pu : 0 < p u
  · rw [if_pos pu] at eq
    exact inside u pu v uv eq
  by_cases pv : 0 < p v
  · rw [if_pos pv] at eq
    exact inside v pv u uv.symm eq.symm
  rw [if_neg pu,if_neg pv] at eq
  rcases Sym2.eq_iff.mp (hh uv eq) with e | e
  · exact pv (e.2 ▸ pr)
  · exact pu (e.1 ▸ pr)


/-- The list excess is truncated at zero in each summand. -/
theorem marked_edges (hn : ¬G.Colorable k) (A : Finset V)
    (adj : ∀ x ∈ A, G.Adj a x) (L : V → Finset (Fin k)) (c : Fin k)
    (available : ∀ x ∈ A, ∃ f : V → Fin k,
      ProperOff G a x f ∧ f a = c ∧ ∀ v, f v ∈ L v) :
    A.card ≤ 2 + ∑ v, ((L v).card - 2) := by
  by_cases exists_r : A.Nonempty
  · obtain ⟨r,hr⟩ := exists_r
    obtain ⟨h,hh,hc,hm⟩ := available r hr
    let T := ↥(A.erase r)
    have mem (x : T) := (mem_erase.mp x.property).2
    choose f hf fc fm using fun x : T => available x.val (mem x)
    let D := switchArc G a h
    choose p hp using fun x : T => solve (fun u v => D u v (f x u)) r
    have same (x : T) := (fc x).trans hc.symm
    have diff (x : T) := switch_diff hn (adj _ hr) (mem_erase.mp x.property).1.symm
      hh (hf x) (same x) (hp x)
    have mark (x : T) : ∃ u, 0 < p x u ∧ ∀ i, f i u = f x u → i = x := by
      refine ⟨x.val,switch_target hn (adj _ hr) hh (hf x) (same x) (hp x),?_⟩
      intro i eq
      have id : f i a = f i x.val := by rw [fc i,eq,← (hf x).conflict hn,fc x]
      have edge := adj _ (mem x)
      rcases Sym2.eq_iff.mp (hf i edge id) with e | e
      · exact Subtype.ext e.2.symm
      · exact (edge.ne' e.2).elim
    have bound := capacity D r f p h L hp hm fm diff mark
    have size : Fintype.card T = A.card - 1 :=
      (Fintype.card_coe _).trans (card_erase_of_mem hr)
    omega
  · rw [not_nonempty_iff_eq_empty.mp exists_r,card_empty]
    exact Nat.zero_le _

end Erdos917
