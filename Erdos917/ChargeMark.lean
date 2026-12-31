import Erdos917.ChargeTotals
import Erdos917.ChargeAvoid
import Erdos917.ChargeChoice

/-!
# The independent set of isolated marks in one class
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ} {f : V → Bool}

open Draw

def pulse (τ : ℝ) (g : V → ℝ) (x : V) : ℝ := τ*g x

structure Trial (w g : V → ℝ) : Prop where
  non : ∀ x, 0 ≤ g x
  cap : ∀ x, g x ≤ 1
  supp : ∀ x, g x ≠ 0 → 0 < w x

def Network.winners (F : Network V I) (X : Finset V) (f : V → Bool) : Finset V :=
  X.filter (fun x => f x = true ∧ Miss (F.near X x) f)

omit [Fintype V] in
theorem Trial.legal (h : Trial w g) (lo : 0 < τ) (hi : τ ≤ 1/256) : Legal (pulse τ g) :=
  fun x => ⟨mul_nonneg lo.le (h.non x),(mul_le_of_le_one_right lo.le (h.cap x)).trans
    (by linarith)⟩

theorem Trial.room (h : Trial w g) (s : State F U w) (pos : 0 < law (pulse τ g) f)
    (hx : x ∈ F.winners X f) : F.room U x := by
  have nz := active pos (mem_filter.mp hx).2.1
  exact s.room x (h.supp x (fun e => nz (by simp [pulse,e])))

theorem Trial.disjoint (h : Trial w g) (s : State F U w) (pos : 0 < law (pulse τ g) f)
    (X : Finset V) : Disjoint U (F.winners X f) :=
  disjoint_left.mpr fun _ hx sel => (h.room s pos sel _ hx).1 rfl

theorem Trial.extend (h : Trial w g) (s : State F U w) (pos : 0 < law (pulse τ g) f)
    (X : Finset V) : F.free (U ∪ F.winners X f) := by
  intro x hx y hy xy
  rcases mem_union.mp hx with ux|wx <;> rcases mem_union.mp hy with uy|wy
  · exact s.free x ux y uy xy
  · exact (h.room s pos wy x ux).2 xy.symm
  · exact (h.room s pos wx y uy).2 xy
  obtain ⟨_,_,no⟩ := mem_filter.mp wx
  obtain ⟨my,hit,_⟩ := mem_filter.mp wy
  exact Bool.false_ne_true ((no y (near_mem.mpr ⟨my,xy⟩)).symm.trans hit)

omit [Fintype V] in
theorem win_count (F : Network V I) (X : Finset V) (f : V → Bool) :
    ((F.winners X f).card:ℝ) = ∑ x ∈ X, keep x f * skip (F.near X x) f := by
  have eq (x) : keep x f * skip (F.near X x) f =
      if f x = true ∧ Miss (F.near X x) f then 1 else 0 := by
    unfold keep skip
    split_ifs <;> first | norm_num <;> done | tauto
  simp_rw [eq]
  rw [← sum_filter]
  simp [Network.winners]

theorem Trial.gain (h : Trial w g) (lo : 0 < τ) (hi : τ ≤ 1/256)
    (F : Network V I) (X : Finset V) :
    τ*(∑ x ∈ X, g x)-τ^2*F.pairs X g ≤
      avg (pulse τ g) (fun f => ((F.winners X f).card:ℝ)) := by
  simp_rw [win_count]
  rw [avg_sum,pairs_eq,Network.hits,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  have hx : x ∉ F.near X x := fun e => (near_mem.mp e).2.ne rfl
  rw [alone _ hx]
  have loss := (h.legal lo hi).loss (F.near X x)
  rw [show ∑ v ∈ F.near X x, pulse τ g v = τ*F.expose X g x by
    simp only [Network.expose,pulse,mul_sum]] at loss
  change _ ≤ τ*g x*_
  linarith only [mul_le_mul_of_nonneg_left loss (mul_nonneg lo.le (h.non x))]

end

end Erdos917.Charge
