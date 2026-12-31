import Erdos917.ProfileParts

/-!
# Degree margins imply the comparisons used to locate the witnesses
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

theorem Parts.uniform (p : Parts G A B C O q β r) (left : θ ≤ β) (right : θ ≤ 1-β)
    (v : V) (hv : v ∈ B ∪ C) : A.card*θ+r < ((near G A v).card:ℝ) := by
  rcases mem_union.mp hv with hb|hc
  · have le := mul_le_mul_of_nonneg_left right p.pos.le
    have deg := p.base_degree ⟨v,hb⟩
    change (A.card:ℝ)*(1-β)+r < (near G A v).card at deg
    linarith only [le,deg]
  · have le := mul_le_mul_of_nonneg_left left p.pos.le
    have deg := p.flip.base_degree ⟨v,hc⟩
    change (A.card:ℝ)*(1-(1-β))+r < (near G A v).card at deg
    linarith only [le,deg]

theorem Parts.intersection (p : Parts G A B C O q β r) (left : θ ≤ β)
    (right : θ ≤ 1-β) (b : B) (vis : q*relative G A q b.val ≤ θ)
    (v : V) (hv : v ∈ B ∪ C) :
    A.card+r < (near G A b.val).card+(near G A v).card := by
  have upper := mul_le_mul_of_nonneg_left vis p.pos.le
  have k : (A.card:ℝ)+r < ((near G A b.val).card:ℝ)+(near G A v).card := by
    linarith only [p.uniform left right v hv,p.deficit b.val,upper]
  exact_mod_cast k

theorem Parts.opposite (p : Parts G A B C O q β r) (b : B)
    (hi : high G A B q β b) (v : V) (hv : v ∈ B) :
    C.card+r < (near G C b.val).card+(near G C v).card := by
  unfold high at hi
  have h := mul_lt_mul_of_pos_left hi p.pos
  have t := p.columns ⟨v,hv⟩
  change A.card*(1+q)+r < ((near G A v).card:ℝ)+(near G C v).card at t
  have k : (C.card:ℝ)+r < ((near G C b.val).card:ℝ)+(near G C v).card := by
    linarith only [h,t,p.other,p.degree b,near_upper G A v,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast k

theorem Parts.cross (p : Parts G A B C O q β r) (x : A) (v : V) (hv : v ∈ C) :
    B.card+r < (near G B x.val).card+(near G B v).card := by
  have t := p.centers ⟨v,hv⟩
  change A.card*(1+q)+r < ((near G A v).card:ℝ)+(near G B v).card at t
  have k : (B.card:ℝ)+r < ((near G B x.val).card:ℝ)+(near G B v).card := by
    linarith only [t,p.rows x,p.side,p.other,near_upper G C x.val,near_upper G A v,
      Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast k

theorem Parts.layout (p : Parts G A B C O q β r) (left : θ ≤ β)
    (right : θ ≤ 1-β) (vis : ∀ b, seen b → q*relative G A q b.val ≤ θ) :
    Layout G A B C O r seen (high G A B q β) :=
  ⟨fun b => p.distinct _ (mem_union_left _ b.property),p.left,p.middle,p.cover,
    fun b hb => p.intersection left right b (vis b hb),p.opposite,p.cross⟩

theorem Parts.all_first (p : Parts G A B C O q θ r) (b : B) :
    q*relative G A q b.val ≤ θ := by
  apply le_of_mul_le_mul_left _ p.pos
  linarith only [p.base_degree b,p.deficit b.val,Nat.cast_nonneg (α := ℝ) r]

end Erdos917.Profile
