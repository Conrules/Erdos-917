import Erdos917.VariationRefined
import Erdos917.VariationShort
import Erdos917.SelectorObstruction

/-!
# Weights forced by a failed private selection
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw
open Selector (Spot Good copies weight mixed_bound cost_bound project
  retained choose_sample link_bound trim_sub)

variable {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V} {t : ℕ} {m : ℝ}

theorem failed_sample {d : Rates} (hd : d.t = (t:ℝ)) {f : Fin t → V} (h : Good A R L k f t)
    (hL : 1 ≤ L) (hk : 1 ≤ k)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (cap : volume d (L^t)*k ≤ (Fintype.card V:ℝ))
    (sub : ∀ x, A x ⊆ N x) (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (small : Capacity N R (Fin t) m)
    (fail : 35840*L^2*m*k < (t:ℝ)*Fintype.card V) :
    let s := ((core A f).card:ℝ)
    let F := copies A sym f (core A f)
    let a := weight L k s (Fintype.card V)
    0 < s ∧ 0 < a ∧ 2*d.t*(a*Real.exp d.b) ≤ 1 ∧
    d.t*(2*d.t*(a*Real.exp d.b)^3*F.exceptions) ≤ d.t*s*a ∧
    ∃ U w, Best F d a U w ∧ d.t*s*a < 28*(∑ x, w x) := by
  let s := ((core A f).card:ℝ)
  let F := copies A sym f (core A f)
  have eq : (Fintype.card (Fin t):ℝ) = d.t := by rw [Fintype.card_fin,hd]
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr n
  have kp : 0 < k := by linarith
  have lp : 0 < L := by linarith
  have vp := one_le_pow₀ hL (n:=t)
  have sp : 0 < s := pos_of_mul_pos_right (np.trans_le h.mass) (by positivity)
  have vert : (Fintype.card (Spot (Fin t) (core A f)):ℝ) = d.t*s := by
    rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_coe,eq]
  have bound := scaled vp kp sp h.mass scale cap
  have bill : (Fintype.card V:ℝ)*Selector.edges A R f ≤ 4*d.t*k*L^2*s^2 := by
    rw [hd]
    exact h.cost
  have cost := cost_weight np hL kp sp bound bill (cost_bound A sym eq f)
  have exc : F.exceptions ≤ 72*d.t^6*L^2*k^3*(L^t)^2 := by
    have r := mixed_bound A sym f (core A f)
    rw [Fintype.card_fin] at r
    refine r.trans ?_
    rw [hd]
    exact (mul_le_mul_of_nonneg_left h.error (by positivity : 0 ≤ 3*(t:ℝ)^3)).trans_eq
      (by ring)
  have rare := rare_weight np hL kp sp (by positivity) h.mass cap exc
  have wp : 0 < weight L k s (Fintype.card V) := by unfold weight; positivity
  have ce := cap_weight hL kp sp bound
  refine ⟨sp,wp,ce,rare,?_⟩
  obtain ⟨U,w,best⟩ := best_exists F d wp
  refine ⟨U,w,best,?_⟩
  have hi := refined_start best wp ce (by rw [vert]; exact cost)
  rw [vert] at hi
  have uu : 140*(U.card:ℝ) < d.t*s*weight L k s (Fintype.card V) := by
    refine (mul_le_mul_of_nonneg_left (project sub off small best.free) (by norm_num : (0:ℝ) ≤ 140)).trans_lt ?_
    rw [hd]
    unfold weight
    field_simp
    linarith only [fail]
  linarith only [hi,uu]

end

end Erdos917.Variation
