import Erdos917.ProfileGeodesic

/-!
# The cost of separating two opposite corners in the smaller parts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem cut_capacity {x x' y y' t : ℝ}
    (hx : t < x) (hy : t < y) (hx' : t < x') (hy' : t < y') :
    t*(x+x'+(y+y')-2*t) < x*y'+x'*y := by
  linarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy'),
    mul_pos (sub_pos.mpr hx') (sub_pos.mpr hy)]

theorem Parts.enclosed (s : Parts G A B C O q β r) (yb : y ∈ B)
    (sub : hits G C y ⊆ W) : A.card*q+r < (W.card:ℝ) :=
  (s.BC_degree yb).trans_le (Nat.cast_le.mpr (card_le_card sub))

/-- Two missing rectangles, with y and z on opposite sides, already
give a strict bound including the degree margin. -/
theorem Parts.split_cost (s : Parts G A B C O q β r) {h : ℝ} (le : h ≤ r)
    (ub : U ⊆ B) (wc : W ⊆ C) (start : U.Nonempty) (stop : (C \ W).Nonempty)
    (fwd : ∀ u ∈ U, ∀ v ∈ C \ W, ¬ G.Adj u v)
    (rev : ∀ u ∈ B \ U, ∀ v ∈ W, ¬ G.Adj u v) :
    (A.card*q+h)*(A.card-2*h) < vacancies G B C := by
  obtain ⟨y,ym⟩ := start
  obtain ⟨z,zm⟩ := stop
  have hw : A.card*q+r < (W.card:ℝ) := by
    apply s.enclosed (ub ym)
    intro v hv
    exact by_contradiction fun h => fwd y ym v (mem_sdiff.mpr ⟨hits_sub hv,h⟩)
      (hits_iff.mp hv).2.symm
  have hu' : A.card*q+r < ((B \ U).card:ℝ) := by
    apply s.flip.enclosed (mem_sdiff.mp zm).1
    intro x hx
    exact mem_sdiff.mpr ⟨hits_sub hx,fun h => fwd x h z zm (hits_iff.mp hx).2⟩
  have pos := add_pos_of_pos_of_nonneg (mul_pos s.pos s.q0) (Nat.cast_nonneg r)
  obtain ⟨v,vm⟩ := card_pos.mp (Nat.cast_pos.mp (pos.trans hw))
  obtain ⟨u,um⟩ := card_pos.mp (Nat.cast_pos.mp (pos.trans hu'))
  have hu : A.card*q+r < (U.card:ℝ) := by
    apply s.flip.enclosed (wc vm)
    intro x hx
    exact by_contradiction fun h => rev x (mem_sdiff.mpr ⟨hits_sub hx,h⟩) v vm (hits_iff.mp hx).2
  have hw' : A.card*q+r < ((C \ W).card:ℝ) := by
    apply s.enclosed (mem_sdiff.mp um).1
    intro x hx
    exact mem_sdiff.mpr ⟨hits_sub hx,fun h => rev u um x h (hits_iff.mp hx).2.symm⟩
  have hb : (U.card:ℝ)+(B \ U).card = B.card := by
    rw [add_comm]
    exact_mod_cast card_sdiff_add_card_eq_card ub
  have hc : (W.card:ℝ)+(C \ W).card = C.card := by
    rw [add_comm]
    exact_mod_cast card_sdiff_add_card_eq_card wc
  have d : A.card*q+h ≤ A.card*q+r := by linarith only [le]
  have bound := cut_capacity (d.trans_lt hu) (d.trans_lt hw) (d.trans_lt hu') (d.trans_lt hw')
  rw [hb,hc,show (B.card:ℝ)+C.card-2*(A.card*q+h) = A.card-2*h by
    linarith only [s.side,s.other]] at bound
  have l := between_vacancies G U (C \ W)
  have m := between_vacancies G (B \ U) W
  rw [between_empty fwd] at l
  rw [between_empty rev] at m
  have v₁ : vacancies G U (C \ W) ≤ vacancies G U C := vacancies_side sdiff_subset
  have v₂ : vacancies G (B \ U) W ≤ vacancies G (B \ U) C := vacancies_side wc
  have v₃ : vacancies G U C + vacancies G (B \ U) C = vacancies G B C := vacancies_split ub
  linarith only [bound,l,m,v₁,v₂,v₃]

end Erdos917.Profile
