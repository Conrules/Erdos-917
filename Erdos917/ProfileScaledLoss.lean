import Erdos917.ProfileScaledPlan
import Erdos917.ProfileContactTotal

/-!
# Loss of target weight under a scaled choice of rows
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
  {J : Finset V} {α₀ β₀ ρ ε : ℝ} {e : V × V}

theorem ScaledPlan.omitted (c : ScaledPlan G A U R Z t)
    (sub : T ⊆ A ×ˢ W) (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2) (pt : 0 ≤ t) :
    (∑ e ∈ T, if e.1 ∈ Z e.2 then ω e else 0) ≤ t*U.card := by
  have raw : (∑ e ∈ T, if e.1 ∈ Z e.2 then ω e else 0) ≤
      ∑ e ∈ A ×ˢ W, if e.1 ∈ Z e.2 then ϕ e.2 else 0 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine sum_le_sum fun e em => ?_
      split
      · exact cap e em
      exact le_rfl
    · intro e em _
      split
      · exact pos _ (mem_product.mp em).2
      exact le_rfl
  rw [sum_product,sum_comm] at raw
  have scale : t*U.card*(∑ w ∈ W, ϕ w) ≤ t*U.card :=
    mul_le_of_le_one_right (by positivity) unit
  rw [Finset.mul_sum] at scale
  refine raw.trans ((sum_le_sum ?_).trans scale)
  intro w wm
  have eq : (A.filter fun x => x ∈ Z w) = Z w := by
    ext x
    exact mem_filter.trans ⟨fun m => m.2,fun m => ⟨(c w).inside m,m⟩⟩
  dsimp only
  rw [←sum_filter,eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (c w).size (pos _ wm)

def Useful (G : SimpleGraph V) (A U R : Finset V) (F : V → V → V → Fin 5)
    (Z : V → Finset V) (ε : ℝ) (e : V × V) : Prop :=
  e.1 ∉ Z e.2 ∧
    ((reversedSet G F (U \ leaveOut G A U R Z e) e).card:ℝ) ≤ ε

theorem Ballots.useful (b : Ballots G A W R r F T ω δ)
    (a : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (adj : ∀ e ∈ T, G.Adj e.1 e.2)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2) (hp : 0 < η) (dd : 0 ≤ δ)
    (c : ScaledPlan G A U R Z t) (pt : 0 ≤ t) (he : 0 < ε) :
    (∑ e ∈ T, ω e) ≤ (∑ e ∈ T.filter (Useful G A U R F Z ε), ω e) +
      t*U.card + U.card*(A.card*η+2*δ/η)/ε := by
  have d := c.omitted (fun _ m => b.rectangle m) pos unit cap pt
  have h := b.plan_reversals a sub wr adj pos unit cap hp dd U Z
  refine le_trans ?_ (add_le_add (add_le_add le_rfl d) (div_le_div_of_nonneg_right h he.le))
  rw [sum_filter,sum_div,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e em
  let m := ((reversedSet G F (U \ leaveOut G A U R Z e) e).card:ℝ)
  have nn := b.pos e em
  have zero : 0 ≤ m*ω e/ε := div_nonneg (mul_nonneg (Nat.cast_nonneg _) nn) he.le
  by_cases off : e.1 ∈ Z e.2
  · rw [if_pos off]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by split <;> first | exact nn | exact le_rfl)) zero
  rw [if_neg off,add_zero]
  by_cases yes : Useful G A U R F Z ε e
  · rw [if_pos yes]
    exact le_add_of_nonneg_right zero
  rw [if_neg yes,zero_add]
  have le : ε ≤ m := le_of_not_ge fun h' => yes ⟨off,h'⟩
  exact (le_div_iff₀ he).mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right le nn)

end Erdos917.Profile
