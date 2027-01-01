import Erdos917.ProfileRestoreCount
import Erdos917.ProfileDensePaths

/-!
# The full first price from an oriented subset of the largest part
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}

theorem Guard.oriented_impossible (h : Guard G A B C O R q β r d p a)
    (e : Anchors G W B C r) (sub : W ⊆ A)
    (many : A.card ≤ W.card+B.card) : False := by
  obtain ⟨z,zm⟩ := card_pos.mp h.flip.many_B
  obtain ⟨zc,zp⟩ := hits_iff.mp zm
  have subR : ({p,a,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,h.ext,h.fixed,h.kept (mem_union_right _ zc)]
  have large (y : V) (m : y ∈ hits G B p ∩ hits G B a) :
      (W ∩ hits G A z) ∩ hits G A y ⊆ hits G A y ∧
       r < ((W ∩ hits G A z) ∩ hits G A y).card := by
    have t : (A.card:ℝ) ≤ W.card+((hits G B p).card:ℝ)+(hits G C p).card := by
      have h₁ : A.card ≤ W.card+(hits G B p).card+(hits G C p).card := by
        have := h.above
        omega
      exact_mod_cast h₁
    refine ⟨inter_subset_right,?_⟩
    have hr : (r:ℝ) < ((W ∩ hits G A z) ∩ hits G A y).card := by
      linarith only [h.above_A (mem_inter.mp m).1,h.flip.above_A zm,t,
        meet_size (W := hits G A z) sub hits_sub,
        meet_size (U := W ∩ hits G A z) (W := hits G A y) (inter_subset_left.trans sub) hits_sub,
        Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast hr
  obtain ⟨y,ym,x,xm,f,col,test⟩ := (h.ready.restrict subset_union_left).sample_col
    subR (four_size _ _ _ _) h.small (inter_subset_left.trans hits_sub)
    h.start_count (fun y => (W ∩ hits G A z) ∩ hits G A y) large
  obtain ⟨yp,ya⟩ := mem_inter.mp ym
  obtain ⟨xw,xz⟩ := mem_inter.mp (mem_inter.mp xm).1
  have c := h.parts.in_view h.crit (sub xw) (hits_sub yp) col
  have ep := c.fixed_two h.row h.edge (hits_iff.mp ya).2.symm (hits_iff.mp yp).2.symm
    (test a (by simp)) (test p (by simp))
  have ez := ((test z (by simp)).1 (hits_iff.mp xz).2.symm).resolve_left
    ((e.first xw (hits_sub yp) col).2 z zc)
  exact c.no_other (by rw [c.conflict]; decide) zp ep ez

theorem Probe.oriented_total (s : Probe G A B C O R q β r d)
    (e : Anchors G W B C r) (sub : W ⊆ A)
    (many : A.card ≤ W.card+B.card) (order : C.card ≤ B.card)
    (pr : p ∈ R) (am : a ∈ hits G A p) :
    (hits G B p).card+(hits G C p).card ≤ B.card := by
  obtain ⟨aa,ap⟩ := hits_iff.mp am
  by_contra! high
  have h : Guard G A B C O R q β r d p a :=
    ⟨s.parts,s.crit,s.ready,s.small,s.pos,s.keepT,pr,s.keepA aa,aa,ap.symm,high,
      lt_of_le_of_lt order high⟩
  exact h.oriented_impossible e sub many

theorem Probe.oriented_price (s : Probe G A B C O R q β r d)
    (e : Anchors G W B C r) (sub : W ⊆ A)
    (many : A.card ≤ W.card+B.card) (order : C.card ≤ B.card)
    (pr : p ∈ R) (am : a ∈ hits G A p) :
    max 0 (A.card*β-((hits G A p).card:ℝ)) ≤
      max 0 (A.card*(1+q)-((hits G A p).card:ℝ)-(hits G B p).card-(hits G C p).card) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (s.oriented_total e sub many order pr am)
  rw [Nat.cast_add] at h
  exact max_le_max le_rfl (by linarith only [s.parts.side,h])

end Erdos917.Profile
