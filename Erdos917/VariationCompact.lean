import Erdos917.VariationFailed

/-!
# A private selection at the shorter scale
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

/-- A dense table with few conflicts per pair admits many simultaneous private choices. -/
theorem compact_selection (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (cap : volume (quickRates t ht) (L^t)*k ≤ (Fintype.card V:ℝ))
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : Capacity N R (Fin t) m) (dense : 2*(Fintype.card V:ℝ)^2 ≤ L*length N) :
    (t:ℝ)*Fintype.card V ≤ 35840*L^2*m*k := by
  have left := retained hL hk size dense
  obtain ⟨f,h⟩ := choose_sample (Fin t) (Fintype.card_fin t) ht hL hk size
    (link_bound N R hL hk) n scale left
  by_contra! fail
  obtain ⟨_,wp,ce,rare,U,w,best,mass⟩ := failed_sample (d:=quickRates t ht)
    rfl h hL hk n scale cap (fun _ _ e => trim_sub e) sym off small fail
  have b := refined_mass best wp (quick_scale ht) ce
  linarith only [mass,b,rare,sum_nonneg (s:=univ) (fun x _ => best.non x)]

end

end Erdos917.Variation
