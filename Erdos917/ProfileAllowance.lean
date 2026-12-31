import Erdos917.ProfileReserve
import Erdos917.ProfileAutomatic

/-!
# Reserving a fixed fraction of the loss budget on each side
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
  {S : Finset V} {η δ γ : ℝ} {n : ℕ}
  {ε : ℝ}

theorem Parts.reserve (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ) (hg : 1 ≤ g)
    (outside : (O.card:ℝ) ≤ w*A.card) (ep : 0 ≤ ε)
    (left : θ ≤ β) (right : θ ≤ 1-β)
    (vis : ∀ b, seen b → q*relative G A q b.val ≤ θ)
    (pal : Palette G A B C r seen M F)
    (fee : lossAt G μ g M + 2*A.card*r + 2*ε*(A.card:ℝ)^2 ≤
      (A.card:ℝ)^2*q^2*(1/6710886400)) :
    Reserve (adjCols G A B) (adjCols G C B) A.card q β w ε
      (fun b => relative G A q b.val) seen := by
  have design := p.layout left right vis
  have pos := p.pos
  have raw : lossAt G μ g M + 2*A.card*r ≤ (A.card:ℝ)^2*q^2*(1/6710886400) :=
    (le_add_of_nonneg_right (by positivity)).trans fee
  refine ⟨p.shore crit low hg outside left right vis (p.control pal raw),?_,?_⟩
  · refine ⟨fun z => lossAt G μ g (keep G seen F M z),
      design.center pal crit low hg outside (by rw [p.other,mul_comm]),?_⟩
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right p.sizes.2.1 (loss_nonneg G μ g pal.sub)
    have j := mul_le_mul_of_nonneg_right p.sizes.1 (by positivity : 0 ≤ (A.card:ℝ)*r)
    have l := mul_le_mul_of_nonneg_right p.sizes.2.1 (by positivity : 0 ≤ 2*ε*(A.card:ℝ)^2)
    linarith only [h,j,l,pal.total_error μ g,mul_le_mul_of_nonneg_left fee pos.le]
  · refine ⟨_,design.outside pal crit low hg outside,?_⟩
    have q2 : q^2 ≤ q := by nlinarith only [p.q0,p.sizes.2.2]
    linarith only [fee,mul_le_mul_of_nonneg_left q2 (sq_nonneg (A.card:ℝ)),
      show 0 ≤ (A.card:ℝ)*r by positivity]

theorem Parts.buy [Fintype V] (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ) (hg : 1 ≤ g)
    (outside : (O.card:ℝ) ≤ w*A.card) (ep : 0 ≤ ε)
    (left : θ ≤ β) (right : θ ≤ 1-β)
    (vis : ∀ b, seen b → q*relative G A q b.val ≤ θ)
    (bound : 5*k+1 ≤ r)
    (few : ((exceptions G G.Adj k).card:ℝ) ≤ δ*(Fintype.card V)^2)
    (test : charge A.card (Fintype.card V) g μ δ r + 2*ε*(A.card:ℝ)^2 ≤
      (A.card:ℝ)^2*q^2*(1/6710886400)) :
    Reserve (adjCols G A B) (adjCols G C B) A.card q β w ε
      (fun b => relative G A q b.val) seen := by
  obtain ⟨F,pal⟩ := p.retained crit bound seen
  apply p.reserve crit low hg outside ep left right vis pal
  unfold charge at test
  unfold lossAt
  linarith only [test,few,missed_orientations G A B k]

end Erdos917.Profile
