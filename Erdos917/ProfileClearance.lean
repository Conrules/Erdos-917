import Erdos917.ProfileBlocks

/-!
# A lower bound for both sides of a split in one neighborhood
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r k : ℕ} {b : B} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

/-- Minimum degree into the part after discarding its non-neighbors of x.
The allowance for exceptional colors is kept separately. -/
noncomputable def slack (G : SimpleGraph V) (A D : Finset V) (q : ℝ) (x : V) : ℝ :=
  A.card*q + (near G D x).card - D.card

theorem slack_le (G : SimpleGraph V) (A B : Finset V) (q : ℝ) (x : V) :
    slack G A B q x ≤ A.card*q := by
  unfold slack
  linarith only [near_upper G B x]

theorem Parts.slack_sum (p : Parts G A B C O q β r) (a : A) :
    (A.card:ℝ)*q + r < slack G A B q a.val + slack G A C q a.val := by
  unfold slack
  linarith only [p.side,p.other,p.rows a]

theorem Parts.slack_pos (p : Parts G A B C O q β r) (a : A) :
    (r:ℝ) < slack G A B q a.val := by
  linarith only [p.slack_sum a,slack_le G A C q a.val]

theorem Parts.lower (p : Parts G A B C O q β r) (c : C) :
    A.card*q + r < ((near G B c.val).card:ℝ) := by
  linarith only [p.centers c,near_upper G A c.val]

theorem View.shade_forced (v : View G A B C r x y f) (t : Tints G x f r {i,j})
    (hi : i ≠ 4) (D : Finset V) {z : V} (hz : f z = i)
    (many : A.card*q+r < ((near G D z).card:ℝ)) :
    slack G A D q x < ((shade D f j).card:ℝ) := by
  unfold slack
  linarith only [t.shade_sum D,v.blank hi D hz,many]

theorem shade_present {D : Finset V} {u : ℝ} (pos : 0 < u)
    (h : u < ((shade D f i).card:ℝ)) : ∃ z : D, f z.val = i := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (shade D f i).card by exact_mod_cast pos.trans h)
  exact ⟨z,shade_iff.mp hz⟩

theorem View.both_shades (v : View G A B C r a.val b.val f)
    (p : Parts G A B C O q β r) (t : Tints G a.val f r {1,2})
    (b' : B) (hb : f b'.val = 2) (c' : C) (hc : f c'.val = 2) :
    slack G A B q a.val < ((shade B f 1).card:ℝ) ∧
    slack G A B q a.val < ((shade B f 2).card:ℝ) ∧
    slack G A C q a.val < ((shade C f 1).card:ℝ) ∧
    slack G A C q a.val < ((shade C f 2).card:ℝ) := by
  have u : Tints G a.val f r {2,1} := by rw [pair_comm]; exact t
  have s := v.shade_forced u (by decide) B hc (p.lower c')
  have k := v.shade_forced u (by decide) C hb (p.flip.lower b')
  obtain ⟨l,hl⟩ := shade_present ((Nat.cast_nonneg _).trans_lt (p.slack_pos a)) s
  obtain ⟨w,hw⟩ := shade_present ((Nat.cast_nonneg _).trans_lt (p.flip.slack_pos a)) k
  exact ⟨s,v.shade_forced t (by decide) B hw (p.lower w),k,
    v.shade_forced t (by decide) C hl (p.flip.lower l)⟩

theorem Parts.shore_disjoint (p : Parts G A B C O q β r) : Disjoint B C := by
  refine disjoint_left.mpr ?_
  intro u hu hc
  have many : 0 < ((near G B u).card:ℝ) :=
    (add_pos_of_pos_of_nonneg (mul_pos p.pos p.q0)
      (Nat.cast_nonneg r)).trans (p.lower ⟨u,hc⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (near G B u).card by exact_mod_cast many)
  exact p.middle z.val z.property u hu (near_iff.mp hz)

theorem View.second_present (v : View G A B C r a.val b.val f)
    (p : Parts G A B C O q β r) : ∃ c : C, f c.val = 2 := by
  have many : r < (near G C b.val).card := by
    have h := (lt_add_of_pos_left (r:ℝ) (mul_pos p.pos p.q0)).trans (p.flip.lower b)
    exact_mod_cast h
  obtain ⟨c,hc,miss⟩ := exists_mem_notMem_of_card_lt_card (v.third.trans_lt many)
  exact ⟨c,Classical.byContradiction fun bad => miss (mem_filter.mpr ⟨hc,bad⟩)⟩

end Erdos917.Profile
