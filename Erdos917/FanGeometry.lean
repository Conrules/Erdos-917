import Erdos917.FanCover
import Erdos917.WitnessCommon

/-!
# Counting the two exclusive neighborhoods seen from a common center
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

theorem fan_side (t : AnchorTriple F a b c) (no : ∀ x ∈ B, ¬F.Adj b x) :
    2*(Fintype.card V+2:ℝ)-2*cost F 4 b-2*cost F 4 c-2*(common3 F a b c).card+
      2*lackIn F B c ≤ 2*((shore F a b c).card:ℝ) := by
  have h : lackIn F B c ≤ overlap F b c := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_absent F).mpr (no x (mem_filter.mp hx).1),
      (mem_absent F).mpr (mem_filter.mp hx).2⟩
  linarith only [t.shore_size,Nat.cast_le (α:=ℝ) |>.mpr h]

theorem fan_sides (t : AnchorTriple F a b c) (no : ∀ x ∈ B, ¬F.Adj b x) :
    4*(Fintype.card V+2:ℝ)-4*cost F 4 b-3*(cost F 4 a+cost F 4 c)-
      4*(common3 F a b c).card+2*(lackIn F B a+(lackIn F B c:ℝ)) ≤
      (2*((shore F a b c).card:ℝ)-cost F 4 a)+(2*((shore F c b a).card:ℝ)-cost F 4 c) := by
  have rev : AnchorTriple F c b a := ⟨t.bc.symm,t.ac.symm,t.ab.symm⟩
  have sym : common3 F c b a = common3 F a b c := by
    ext x
    simp only [mem_common3]
    tauto
  have other := fan_side rev no
  rw [sym] at other
  linarith only [other,fan_side t no]

theorem fan_holes (l : A ⊆ shore F a b c) (r : C ⊆ shore F c b a) (sub : Q ⊆ B) :
    (holes F A Q:ℝ)+holes F C Q ≤ holes F (outNbr F b) B := by
  have dis : Disjoint A C := disjoint_left.mpr fun _ hx hy =>
    ((mem_shore F).mp (l hx)).2.1 ((mem_shore F).mp (r hy)).2.2.2
  have incl : A ∪ C ⊆ outNbr F b := by
    intro x hx
    apply (mem_outNbr F).mpr
    rcases mem_union.mp hx with ha|hc
    · exact ((mem_shore F).mp (l ha)).2.2.1
    exact ((mem_shore F).mp (r hc)).2.2.1
  have h := holes_mono (F:=F) le_rfl incl sub
  unfold holes at *
  rw [sum_union dis] at h
  exact_mod_cast h

theorem fan_columns (h : ∀ x ∈ B, x ≠ b ∧ ¬F.Adj b x) (a c : V) :
    ∃ Q ⊆ B, Q ⊆ shore F b a c ∧ Q ⊆ shore F b c a ∧
      (B.card:ℝ)-(lackIn F B a+(lackIn F B c:ℝ)) ≤ Q.card := by
  let Q := (B.filter (F.Adj a)).filter (F.Adj c)
  have both (x) (hx : x ∈ Q) : x ∈ B ∧ F.Adj a x ∧ F.Adj c x := by
    simp only [Q,mem_filter] at hx
    exact ⟨hx.1.1,hx.1.2,hx.2⟩
  refine ⟨Q,fun _ hx => (both _ hx).1,?_,?_,restricted_common F B a c⟩
  · intro x hx
    obtain ⟨hb,ax,cx⟩ := both x hx
    exact (mem_shore F).mpr ⟨(h x hb).1,(h x hb).2,ax,cx⟩
  intro x hx
  obtain ⟨hb,ax,cx⟩ := both x hx
  exact (mem_shore F).mpr ⟨(h x hb).1,(h x hb).2,cx,ax⟩

end Erdos917
