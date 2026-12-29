import Erdos917.ReuseHeavy

/-!
# The cost of exceptional incidences with low multiplicity
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


/-- A menu may be selected separately at each row. It need not contain all witnesses. -/
def Routes (G : SimpleGraph V) (X Y : Finset V) (P : V → V → Prop)
    (S : V → Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, Remaining G X Y P x y →
    ∃ p ∈ S x, ¬ P p x ∧ y ∈ columns G X Y x p

theorem one_charge {S : V → Finset V} (route : Routes G X Y P S)
    (pos : 0 ≤ D) {x : V} (hx : x ∈ X) :
    ((Y.filter (Remaining G X Y P x)).card:ℝ) ≤
      ((Y.filter (Frequent G X Y P D x)).card:ℝ) + (S x).card * D := by
  let A := Y.filter (Frequent G X Y P D x)
  let U := (S x).filter fun p => ((columns G X Y x p).card:ℝ) < D
  let B := U.biUnion (columns G X Y x)
  have sub : Y.filter (Remaining G X Y P x) ⊆ A ∪ B := by
    intro y hy
    obtain ⟨mem,h⟩ := mem_filter.mp hy
    obtain ⟨p,hp,off,one⟩ := route x hx y mem h
    rcases lt_or_ge ((columns G X Y x p).card:ℝ) D with low | high
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,low⟩,one⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,p,off,one,high⟩))
  have bound : (B.card:ℝ) ≤ (S x).card * D := by
    calc
      _ ≤ ∑ p ∈ U, ((columns G X Y x p).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s:=U) (t:=columns G X Y x))
      _ ≤ ∑ _p ∈ U, D := sum_le_sum fun _ h => le_of_lt (mem_filter.mp h).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) pos
  have le := (card_le_card sub).trans (card_union_le A B)
  have r : ((Y.filter (Remaining G X Y P x)).card:ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast le
  exact r.trans (add_le_add le_rfl bound)

noncomputable def cost (X : Finset V) (S : V → Finset V) : ℝ :=
  ∑ x ∈ X, ((S x).card:ℝ)

theorem charge {S : V → Finset V} (route : Routes G X Y P S) (pos : 0 ≤ D) :
    Avoiding.count X Y (Remaining G X Y P) ≤
      Avoiding.count X Y (Frequent G X Y P D) + cost X S * D := by
  simp only [Avoiding.count,sum_boole,cost,sum_mul,← sum_add_distrib]
  exact sum_le_sum fun _ hx => one_charge route pos hx

theorem limited [Fintype V] {S : V → Finset V} (route : Routes G X Y P S)
    (left : Residual G X P m) (right : TraceBound G Y k) (pos : 0 < D) (t : ℕ) :
    (Avoiding.count X Y (Remaining G X Y P) - cost X S * D) * D^t ≤
      m*(Y.card:ℝ)^(t+1) + (X.card:ℝ)^2*(k:ℝ)^(t+1) := by
  exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (charge route pos.le))
    (pow_nonneg pos.le t)).trans (frequent left right pos t)

end Erdos917.Reuse
