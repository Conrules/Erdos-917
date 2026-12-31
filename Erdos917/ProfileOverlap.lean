import Erdos917.ProfilePair

/-!
# The principal colors at the two ends meet in exactly one color
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q θ β w : ℝ}
  {P Q : Finset (Fin 5)} {k : ℕ} {i j d l : Fin 5}

theorem different (h : ProperOff G x y f) (u v : V)
    (adj : G.Adj u v) (avoid : f u ≠ f x) (same : f y = f x) :
    f u ≠ f v := by
  intro he
  rcases Sym2.eq_iff.mp (h adj he) with e|e
  · exact avoid (congrArg f e.1)
  · exact avoid ((congrArg f e.1).trans same)

theorem pair_of_two (hi : i ∈ P) (hj : j ∈ P) (ne : i ≠ j)
    (small : P.card ≤ 2) : P = {i,j} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rcases mem_insert.mp hz with e|e
    · exact e.symm ▸ hi
    · exact (mem_singleton.mp e).symm ▸ hj
  · simpa [ne] using small

theorem Parts.all_avoid (p : Parts G A B C O q β r) (t : Tints G a.val f r P)
    (h : ProperOff G a.val b.val f) (same : f b.val = f a.val) (u : A) :
    P.card = 2 ∧ f u.val ∉ P := by
  obtain ⟨v,z,vu,zu,vp,zp,vz⟩ := p.common_edge t u
  have vx : f v.val ≠ f a.val := fun e => t.avoid (e ▸ vp)
  have zx : f z.val ≠ f a.val := fun e => t.avoid (e ▸ zp)
  have ne := different h _ _ vz vx same
  have uv := (different h _ _ vu vx same).symm
  have uz := (different h _ _ zu zx same).symm
  rw [pair_of_two vp zp ne t.size]
  simp [ne,uv,uz]

theorem Parts.overlap (p : Parts G A B C O q β r)
    (t : Tints G a.val f r P) (s : Tints G b.val f r Q) :
    ∃ l, l ∈ P ∧ l ∈ Q := by
  have large : (C.card:ℝ)+r+r <
      ((near G C a.val).card:ℝ)+(near G C b.val).card := by
    linarith only [p.rows a,p.columns b,p.side,p.other,
      near_upper G B a.val,near_upper G A b.val]
  have many : Fintype.card C + r <
      ((near G C a.val).filter fun u => f u.val ∈ P).card + (near G C b.val).card := by
    rw [Fintype.card_coe]
    have cnt := card_filter_add_card_filter_not (s := near G C a.val) (fun u => f u.val ∈ P)
    have le := t.rare C
    have h' : C.card+r+r < (near G C a.val).card+(near G C b.val).card := by
      exact_mod_cast large
    omega
  rw [add_comm _ (near G C b.val).card] at many
  obtain ⟨v,good,_,tint⟩ := shared (R := fun z : C => f z.val ∉ Q) (s.rare C) many
  exact ⟨_,(mem_filter.mp good).2,not_not.mp tint⟩

theorem Parts.fresh (p : Parts G A B C O q β r)
    (s : Tints G b.val f r Q) (avoid : ∀ u : A, f u.val ∉ P) :
    ∃ i, i ∈ Q ∧ i ∉ P := by
  have big : (r:ℝ) < (near G A b.val).card := by
    have w := mul_le_mul_of_nonneg_left p.far p.pos.le
    have z := mul_pos p.pos p.q0
    linarith only [p.base_degree b,w,z]
  have lt : r < (near G A b.val).card := by exact_mod_cast big
  obtain ⟨v,vn,hv⟩ := exists_mem_notMem_of_card_lt_card ((s.rare A).trans_lt lt)
  have ok : f v.val ∈ Q := by
    by_contra he
    exact hv (mem_filter.mpr ⟨vn,he⟩)
  exact ⟨_,ok,avoid v⟩

end Erdos917.Profile
