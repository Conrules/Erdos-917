import Erdos917.VariationTriangle

/-!
# Adding one vertex and removing the weights in its closed neighborhood
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W : Finset V} {w g : V → ℝ} {a r q : ℝ}

def localPart (F : Network V I) (x : V) : Finset V := insert x (F.inside x)

def region (F : Network V I) (x : V) : Finset V := localPart F x ∪ F.far x

def dropAt (F : Network V I) (w : V → ℝ) (x y : V) : ℝ :=
  if y ∈ region F x then -w y else 0

theorem local_mem : y ∈ localPart F x ↔ y = x ∨ (F.graph.Adj x y ∧ F.tag y = F.tag x) :=
  by rw [localPart,mem_insert,in_inside]

theorem region_mem : y ∈ region F x ↔ y = x ∨ F.graph.Adj x y := by
  rw [region,mem_union,local_mem,Network.far,near_mem,in_away]
  by_cases eq : F.tag y = F.tag x <;> simp [eq]

theorem local_mass (s : Best F d a U w) (ha : 0 < a) (hx : 0 < w x) :
    (∑ y ∈ localPart F x, w y) ≤ 2 := by
  have out : x ∉ F.inside x := fun e => (in_inside.mp e).1.ne rfl
  rw [localPart,sum_insert out]
  linarith only [s.small x,s.own ha hx]

theorem region_mass (s : Best F d a U w) (ha : 0 < a) (hx : 0 < w x) :
    (∑ y ∈ region F x, w y) ≤ 2+d.t := by
  have e : (∑ y ∈ localPart F x ∪ F.far x, w y)+(∑ y ∈ localPart F x ∩ F.far x, w y) =
      (∑ y ∈ localPart F x, w y)+∑ y ∈ F.far x, w y := sum_union_inter
  unfold region
  linarith only [local_mass s ha hx,s.other ha hx,e,
    sum_nonneg (s:=localPart F x ∩ F.far x) fun y _ => s.non y]

theorem drop_feasible (F : Network V I) (non : ∀ v, 0 ≤ w v)
    (cap : ∀ v, 2*w v ≤ 1) (x : V) :
    Feasible 1 (region F x) w (dropAt F w x) := by
  refine ⟨le_rfl,non,fun y => by linarith only [cap y],?_,?_,?_⟩
  · intro y
    unfold dropAt
    split <;> linarith only [non y]
  · intro y
    unfold dropAt
    split <;> linarith only [non y]
  intro y out
  exact if_neg out

theorem inserted (s : State F U w) (hx : 0 < w x)
    (h : Feasible 1 (region F x) w (dropAt F w x)) :
    State F (insert x U) (up w (dropAt F w x)) := by
  have r := s.room x hx
  have v := h.state_up s
  refine ⟨?_,v.non,v.small,?_⟩
  · intro y hy z hz
    rcases mem_insert.mp hy with eq|mem
    · subst y
      rcases mem_insert.mp hz with eq|mem
      · subst z; exact fun e => e.ne rfl
      exact (r z mem).2
    rcases mem_insert.mp hz with eq|u
    · subst z; exact fun e => (r y mem).2 e.symm
    exact s.free y mem z u
  intro y pos z hz
  rcases mem_insert.mp hz with eq|mem
  · subst z
    have out : y ∉ region F x := by
      intro hy
      simp [up,dropAt,hy] at pos
    exact ⟨fun e => out (region_mem.mpr (Or.inl e)),
      fun e => out (region_mem.mpr (Or.inr e.symm))⟩
  exact v.room y pos z mem

theorem drop_cost (s : Best F d a U w) (ha : 0 < a) (hx : 0 < w x)
    (cap : ∀ v, 2*w v ≤ 1) : 49 ≤ F.penalty d (dropAt F w x) := by
  have h := drop_feasible F s.non cap x
  have eq : x ∉ U := fun e => (s.room x hx x e).1 rfl
  have raw := compare h s ha (inserted s.toState hx h)
  rw [card_insert_of_notMem eq,Nat.cast_add,Nat.cast_one] at raw
  have small : log (1+(1:ℝ))/d.b*(∑ y ∈ region F x, w y) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ d.length]
    have u : log (1+(1:ℝ)) ≤ 1 := by
      linarith only [log_le_sub_one_of_pos (show 0 < (1:ℝ)+1 by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right u
      (sum_nonneg (s:=region F x) fun y _ => s.non y),region_mass s ha hx,d.wide,d.size]
  linarith only [raw,small]

end

end Erdos917.Variation
