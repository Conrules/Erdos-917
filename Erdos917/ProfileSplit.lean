import Erdos917.ProfileClearance
import Erdos917.ProfileTintLoss

/-!
# An exact missing pair obstruction to changing orientation
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r k : ℕ} {b : B} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

theorem shade_product {s t u w x₁ x₂ y₁ y₂ l m h k e d : ℝ}
    (s0 : 0 ≤ s) (t0 : 0 ≤ t)
    (sx : s ≤ x₁) (sz : s ≤ x₂) (ty : t ≤ y₁) (tw : t ≤ y₂)
    (su : s ≤ u) (tu : t ≤ u) (e0 : 0 ≤ e) (d0 : 0 ≤ d)
    (tot : e + d ≤ w)
    (xx : s + h ≤ x₁ + x₂ + e) (yy : t + k ≤ y₁ + y₂ + d)
    (paid : x₁*y₁ + x₂*y₂ ≤ l) (fee : m = s*k + t*h - u*w) :
    m ≤ l := by
  linarith only [mul_nonneg (sub_nonneg.mpr sx) (sub_nonneg.mpr ty),
    mul_nonneg (sub_nonneg.mpr sz) (sub_nonneg.mpr tw),
    mul_le_mul_of_nonneg_left xx t0,mul_le_mul_of_nonneg_left yy s0,
    mul_le_mul_of_nonneg_right su d0,mul_le_mul_of_nonneg_right tu e0,
    mul_le_mul_of_nonneg_left tot (s0.trans su),paid,fee]

/-- If the common principal color occurs anywhere in the column part,
the missing pairs pay for two oppositely oriented sides. -/
theorem View.split_cost (v : View G A B C r a.val b.val f)
    (p : Parts G A B C O q β r) (t : Tints G a.val f r {1,2})
    (b' : B) (hb : f b'.val = 2) :
    slack G A B q a.val * (A.card*β) +
    slack G A C q a.val * (A.card*(1-β)) - A.card*q*r ≤ vacancies G B C := by
  obtain ⟨c,hc⟩ := v.second_present p
  obtain ⟨s₁,s₂,t₁,t₂⟩ := v.both_shades p t b' hb c hc
  have s0 := ((Nat.cast_nonneg _).trans_lt (p.slack_pos a)).le
  have t0 := ((Nat.cast_nonneg _).trans_lt (p.flip.slack_pos a)).le
  refine shade_product (h := A.card*(1-β)) (k := A.card*β) s0 t0 s₁.le s₂.le t₁.le t₂.le
    (slack_le G A B q a.val) (slack_le G A C q a.val)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (t.total_loss p.shore_disjoint) ?_ ?_
    (v.shade_cost (i := 1) (j := 2) (by decide) (by decide) (by decide)) rfl
  · unfold slack
    linarith only [p.side,shade_count G B a.val f 1 2]
  · unfold slack
    linarith only [p.other,shade_count G C a.val f 1 2]

theorem View.split_floor (v : View G A B C r a.val b.val f)
    (p : Parts G A B C O q β r) (t : Tints G a.val f r {1,2})
    (qθ : q ≤ θ)
    (b' : B) (hb : f b'.val = 2) :
    (A.card:ℝ)^2*q*θ + A.card*(β-θ)*slack G A B q a.val +
      A.card*(1-β-θ)*slack G A C q a.val < vacancies G B C := by
  have ht := mul_pos p.pos (p.q0.trans_le qθ)
  linarith only [v.split_cost p t b' hb,
    mul_lt_mul_of_pos_right (p.slack_sum a) ht,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left qθ p.pos.le)
      (Nat.cast_nonneg (α := ℝ) r)]

/-- Both directions are covered by the same estimate, taking the
smaller of the two missing degree budgets as θ. -/
theorem View.no_split (v : View G A B C r a.val b.val f)
    (p : Parts G A B C O q β r) (t : Tints G a.val f r {1,2})
    (left : θ ≤ β) (right : θ ≤ 1-β) (qθ : q ≤ θ)
    (cost : vacancies G B C ≤ (A.card:ℝ)^2*q*θ) :
    ∀ b' : B, f b'.val ≠ 2 := by
  intro b' hb
  have s0 := ((Nat.cast_nonneg _).trans_lt (p.slack_pos a)).le
  have t0 := ((Nat.cast_nonneg _).trans_lt (p.flip.slack_pos a)).le
  linarith only [v.split_floor p t qθ b' hb,cost,
    mul_nonneg (mul_nonneg p.pos.le (sub_nonneg.mpr left)) s0,
    mul_nonneg (mul_nonneg p.pos.le (sub_nonneg.mpr right)) t0]

end Erdos917.Profile
