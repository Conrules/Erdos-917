import Erdos917.ReserveTriangle
import Erdos917.CenterLimit
import Erdos917.RateCapped

/-!
# Keeping the exact excess on the common neighborhood

The statements below do not need the bounds for the three private
batches. In particular we can raise the total cost threshold.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

structure CentralBudget (t : Data) (x y z : Loss) (w : ℝ) : Prop extends Combined t x y z where
  non : 0 ≤ w
  quartet : 3*w ≥ t.u*(5*t.n-3*t.sum-t.z-3*t.d.c)
  mark : w ≥ t.u*(2*t.n-t.sum-t.a.c-t.d.c)
  reach : w ≥ t.u*(2*t.u+(t.a.q+t.b.q+t.d.q)-t.d.c) + (x.f+y.f+z.f)
  supply : w ≥ t.u*(t.n-2*(t.sum+t.u-t.n)-(t.a.m+t.b.m+t.d.m)+t.u-t.d.c) +
    (x.g+y.g+z.g)

  retain : w ≤ t.left

theorem central_budget (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F)
    (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    CentralBudget (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃)
      (extraCost F (common3 F a b c) (cost F 4 c)) := by
  have prices := fun z hz => h.toAnchorTriple.loss_totals crit scr.toCoupled scr.le m₁ q₁ m₂ q₂ m₃ q₃
    (z := z) hz
  have first := reserve_cost (r := cost F 4 c) F fun z hz => (prices z hz).1
  have second := reserve_cost (r := cost F 4 c) F fun z hz => (prices z hz).2
  refine ⟨combined_of_shores h crit scr.toCoupled scr.le low u₁ u₂ u₃,?_,?_,?_,?_,?_,?_⟩
  · apply sum_nonneg
    intro x hx
    obtain ⟨ax,bx,_⟩ := mem_common3.mp hx
    exact sub_nonneg.mpr (h.third _ (by simp [ax,bx]))
  · have pay := reserve_cost (r := cost F 4 c) (A := common3 F a b c)
      (s := (5*(Fintype.card V+2 : ℝ)-((missesThree F a b c).card+5 : ℝ))/3 -
        (cost F 4 a+cost F 4 b+cost F 4 c)) F (by
        intro z hz
        obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
        linarith only [h.toAnchorTriple.shifted_four crit scr.toCoupled scr.le az bz cz])
    simp only [Data.sum,graphData,side]
    linarith only [pay]
  · simp only [Data.sum,graphData,side]
    apply reserve_cost
    intro z hz
    obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
    linarith only [marked_cost crit scr.toCoupled scr.le h.ab h.ac h.bc az bz (scr.le cz)]
  · simp only [graphData,side,losses]
    rw [common3_rotate F b c a,common3_rotate F a b c]
    linarith only [first]
  · simp only [Data.sum,graphData,side,losses]
    rw [common3_rotate F b c a,common3_rotate F a b c]
    linarith only [second]
  rw [data_left]
  exact le_add_of_nonneg_left h.exterior_nonneg

theorem relaxed_common (t : AnchorTriple F a b c) (scr : Screened G F)
    (low : totalCost F 4 < 0.3958*(Fintype.card V : ℝ)^2)
    {p : ℝ} (hp : ∀ v, p ≤ cost F 4 v) :
    ((common3 F a b c).card : ℝ) + (Erdos917.shore F a b c).card + p ≤
      0.802*((Fintype.card V : ℝ)+2) := by
  have cut := center_limit (P := p-0.002*((Fintype.card V : ℝ)+2)) (σ := 0.002)
    scr low (fun v => by linarith only [hp v]) (by norm_num) (by norm_num)
  linarith only [cut.shore t scr.le]

end Erdos917.Accounts
