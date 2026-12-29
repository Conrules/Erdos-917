import Erdos917.PairedShore
import Erdos917.RateFlow

/-!
# Uniform row estimates after reserving one incidence per matched edge
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

/-- A row with baseline m can charge the positive excess over m.
The charge is bounded for every nonnegative discount t of at most T-e. -/
def RowPrice (m d T e U : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t+e ≤ T → (d-m)*t ≤ U

namespace RowPrice
variable {m d T e U k l D H W Y r : ℝ}

theorem add {d' U' : ℝ} (h : RowPrice m d T e U) (g : RowPrice 0 d' T e U') :
    RowPrice m (d+d') T e (U+U') := by
  intro t ht b
  linarith only [h t ht b,g t ht b]

theorem cap (h : RowPrice m d T e U) (pos : 0 ≤ U) (pe : 0 ≤ e)
    (pk : 0 ≤ k) (one : r ≤ k) (two : r ≤ d-m) :
    T*max 0 r ≤ U+k*e := by
  rcases le_total r 0 with z|z
  · rw [max_eq_left z,mul_zero]
    exact add_nonneg pos (mul_nonneg pk pe)
  rw [max_eq_right z]
  have edge := mul_le_mul_of_nonneg_right one pe
  rcases le_total T e with less|more
  · linarith only [pos,edge,mul_le_mul_of_nonneg_right less z]
  have pr := sub_nonneg.mpr more
  linarith only [h (T-e) pr (by linarith),edge,mul_le_mul_of_nonneg_right two pr]

theorem tangent (pw : 0 ≤ W) (py : 0 ≤ Y) (pd : 0 ≤ D) (ph : 0 ≤ H)
    (bound : r ≤ W*Y) (pay : T*r ≤ Y*D+W*H) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    0 ≤ 4*k*l*(k*D+l*H-r) + (k*W+l*Y-k*l*T)^2 := by
  have raw := priced_rectangle (M:=W*Y-r) (t:=T) pw py pd ph hk hl (sub_nonneg.mpr bound)
    (by rwa [sub_sub_cancel])
  linarith only [raw]

end RowPrice

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c z : V}
    {m i q τ : ℕ} {u : ℝ}

theorem ShoreData.neighbor_price (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (rate : TriangleRate F τ) (min : ∀ v, u ≤ cost F 4 v)
    (floor : ∀ v ∈ shore F a b c, cost F 4 a ≤ cost F 4 v)
    (bz : F.Adj b z) :
    RowPrice m ((shore F a b c).filter (F.Adj z)).card
      (u+(τ:ℝ)/1000 * (Fintype.card V+2)-2*cost F 4 a-cost F 4 b) (cost F 4 z-cost F 4 a)
      (extraCost F (shore F a b c) (cost F 4 a)-m*pairPrice F a b c) := by
  intro t ht b'
  linarith only [s.paired_neighbors p crit scr rate min floor bz ht b']

theorem row_of_edges (F : SimpleGraph V) (X : Finset V) {T e c : ℝ}
    (floor : ∀ x ∈ X, c ≤ cost F 4 x)
    (pay : ∀ x ∈ X, F.Adj z x → T ≤ cost F 4 x-c+e) :
    RowPrice 0 (X.filter (F.Adj z)).card T e (extraCost F X c) := by
  intro t _ b'
  rw [sub_zero,← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g:=fun x => cost F 4 x - c) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hx _ => sub_nonneg.mpr (floor _ hx)))
  intro x hx
  linarith only [pay x (mem_filter.mp hx).1 (mem_filter.mp hx).2,b']

end Erdos917
