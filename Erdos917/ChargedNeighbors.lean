import Erdos917.Internal

/-!
# Two centers for a set of vertices with a degree requirement

Each vertex of H needs a certain total of its own cost and its degree
in W. A cheap vertex and, when needed, a cheap neighbor in H give
pointwise lower bounds whose weights sum to the price of an edge.
-/

namespace Erdos917.Demand
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {W H : Finset V} {c : V → ℝ}
    {r t : ℝ}

structure Priced (F : SimpleGraph V) (c : V → ℝ) (W H : Finset V) (r t : ℝ) : Prop where
  sub : H ⊆ W
  non : ∀ z ∈ W, 0 ≤ c z
  edge : ∀ x ∈ W, ∀ y ∈ W, F.Adj x y → r ≤ c x + c y
  triangle : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, F.Adj x y → F.Adj x z → F.Adj y z →
    3*r ≤ c x + c y + c z
  degree : ∀ p ∈ H, t ≤ c p + ((W.filter (F.Adj p)).card : ℝ)

theorem Priced.one_row (a : Priced F c W H r t) {p : V} (hp : p ∈ H)
    (low : ∀ z ∈ H, c p ≤ c z) (wide : ∀ z ∈ H, F.Adj p z → r ≤ c z)
    (z : V) (hz : z ∈ W) :
    (if z ∈ H then c p else 0) + (if F.Adj p z then r-c p else 0) ≤ c z := by
  by_cases h : z ∈ H <;> by_cases e : F.Adj p z <;> simp only [ite_true,ite_false, h, e]
  · linarith only [wide z h e]
  · linarith only [low z h]
  · linarith only [a.edge p (a.sub hp) z hz e]
  · linarith only [a.non z hz]

theorem Priced.pair_row (a : Priced F c W H r t) {p q : V}
    (hp : p ∈ H) (hq : q ∈ H) (pq : F.Adj p q)
    (low : ∀ z ∈ H, c p ≤ c z) (next : ∀ z ∈ H, F.Adj p z → c q ≤ c z)
    (pr : c p ≤ r) (qr : c q ≤ r) (z : V) (hz : z ∈ W) :
    (if z ∈ H then c p+c q-r else 0) + (if F.Adj p z then r-c p else 0) +
        (if F.Adj q z then r-c q else 0) ≤ c z := by
  have pW := a.sub hp
  have qW := a.sub hq
  by_cases h : z ∈ H <;> by_cases e : F.Adj p z <;> by_cases f : F.Adj q z <;>
    simp only [ite_true,ite_false,h,e,f]
  · linarith only [a.triangle p pW q qW z hz pq e f,pr,qr]
  · linarith only [next z h e]
  · linarith only [low z h]
  · linarith only [low z h,qr]
  · linarith only [a.triangle p pW q qW z hz pq e f,a.non p pW,pr]
  · linarith only [a.edge p pW z hz e]
  · linarith only [a.edge q qW z hz f]
  · linarith only [a.non z hz]

theorem sum_flag (W : Finset V) (P : V → Prop) [DecidablePred P] (v : ℝ) :
    (∑ x ∈ W, if P x then v else 0) = ((W.filter P).card : ℝ)*v := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem sum_members (sub : H ⊆ W) (v : ℝ) :
    (∑ x ∈ W, if x ∈ H then v else 0) = (H.card : ℝ)*v := by
  have eq : W.filter (· ∈ H) = H := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
  rw [sum_flag,eq]

end Erdos917.Demand
