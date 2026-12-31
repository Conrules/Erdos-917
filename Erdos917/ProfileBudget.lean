import Erdos917.ProfileRetain

/-!
# A single budget for the two sets of error terms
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

noncomputable def charge (a n g μ δ r : ℝ) : ℝ :=
  ColumnElim.allowance a g (30*μ) (30*μ) + 4*(δ*n^2) + 2*a*r

theorem Parts.sizes (p : Parts G A B C O q β r) :
    (B.card:ℝ) ≤ A.card ∧ (C.card:ℝ) ≤ A.card ∧ q ≤ 1 := by
  constructor
  · linarith only [p.side,mul_le_mul_of_nonneg_left p.le p.pos.le]
  constructor
  · linarith only [p.other,mul_le_mul_of_nonneg_left p.far p.pos.le]
  · linarith only [p.q0,p.le,p.far]

theorem loss_nonneg (G : SimpleGraph V) (μ g : ℕ) (sub : ∀ b, M b ⊆ adjCols G A B b) :
    0 ≤ lossAt G μ g M := by
  have miss : 0 ≤ missedMarks (adjCols G A B) M :=
    sum_nonneg fun b _ => sub_nonneg.mpr (by exact_mod_cast card_le_card (sub b))
  unfold lossAt ColumnElim.allowance
  positivity

theorem Parts.control (p : Parts G A B C O q β r)
    (pal : Palette G A B C r seen M F)
    (fee : lossAt G μ g M + 2*A.card*r ≤ (A.card:ℝ)^2*q^2*(1/6710886400)) :
    Typical G A B C q r μ g seen := by
  have pos := p.pos
  have ab := p.sizes.1
  have ac := p.sizes.2.1
  have bound : q^2 ≤ q := by nlinarith only [p.q0,p.sizes.2.2]
  refine ⟨M,F,pal,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right ac (loss_nonneg G μ g pal.sub)
    have j := mul_le_mul_of_nonneg_right ab (by positivity : 0 ≤ (A.card:ℝ)*r)
    linarith only [h,j,mul_le_mul_of_nonneg_left fee pos.le]
  · have h := mul_le_mul_of_nonneg_left bound (sq_nonneg (A.card:ℝ))
    linarith only [fee,h,show 0 ≤ (A.card:ℝ)*r by positivity]

end Erdos917.Profile
