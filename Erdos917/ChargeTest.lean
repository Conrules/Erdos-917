import Erdos917.ChargeCompare

/-!
# A deterministic inequality for every choice of weights and exceptions
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ} {r : V → Prop}

theorem reduce_test {d : Rates} {τ M P H Z O T : ℝ} (lo : 0 < τ) (hi : τ ≤ 1/256)
    (mv : 0 ≤ M) (pairs : 0 ≤ P) (lost : 0 ≤ Z)
    (hit : H ≤ d.t*M) (rate : 1 ≤ τ*Real.exp (2*d.b))
    (cut : (d.b:ℝ)*O ≤ 4*τ*H)
    (raw : 100*(τ*M-τ^2*P) ≤ 2*τ*M+(Z+O+2/d.b*(τ*H))+4*(τ*T)) :
    97*M ≤ P+Real.exp (2*d.b)*Z+4*T := by
  have thin : O+2/d.b*(τ*H) ≤ τ*M := by
    apply le_of_mul_le_mul_left _ d.length
    rw [mul_add,← mul_assoc (d.b:ℝ) (2/d.b),mul_div_cancel₀ _ d.length.ne']
    have a : 6*d.t ≤ d.b := by linarith only [d.wide,d.size]
    linarith only [cut,mul_le_mul_of_nonneg_left hit lo.le,
      mul_le_mul_of_nonneg_right a (mul_nonneg lo.le mv)]
  have save : 100*τ^2*P ≤ τ*P :=
    mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right hi lo.le,lo]) pairs
  apply le_of_mul_le_mul_left _ lo
  linarith only [thin,save,raw,mul_le_mul_of_nonneg_right rate lost]

theorem Best.test (s : Best F d a U w) (c : Control F d w) (h : Trial w g)
    (ha : 0 < a) (i : I) (r : V → Prop) :
    let X := F.part i
    let Y := F.away i
    97*(∑ v ∈ X, g v) ≤ F.pairs X g + Real.exp (2*d.b)*tossed Y w r +
      4*F.triples X Y g w (gate r) := by
  intro X Y
  obtain ⟨τ,lo,hi,rate,cut⟩ := h.scale c.non F X Y d
  have z : 0 ≤ tossed Y w r := by
    apply sum_nonneg
    intro v _
    split
    · exact le_rfl
    exact c.non v
  exact reduce_test lo hi (sum_nonneg fun v _ => h.non v) (pairs_nonneg F X h.non)
    z (h.hits_far c i) rate cut (s.raw c h ha lo hi i r)

end

end Erdos917.Charge
