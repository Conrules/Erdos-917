import Erdos917.ProfileGeodesic

/-!
# The endpoint contribution on paths with two or four positions
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

/-- A near-complete row neighborhood at p rules out a highly connected
endpoint in either part. This argument uses only the four-point tests. -/
theorem Probe.endpoint_gain (s : Probe G A B C O R q β r d)
    (pr : p ∈ R) (ym : y ∈ hits G B p) (zm : z ∈ hits G C p)
    (high : A.card*(1-q) ≤ ((hits G A p).card:ℝ)) :
    A.card*(1-β+q)+r < ((hits G A y).card:ℝ) := by
  have yb := hits_sub ym
  by_contra! low
  have link : ∀ b ∈ B, Linked G C r b y := by
    intro b bb
    apply linked_of_sum
    rw [near_hits,near_hits]
    have wide : (C.card:ℝ)+r < ((hits G C b).card:ℝ)+(hits G C y).card := by
      linarith only [s.parts.deg_B yb,s.parts.BC_degree bb,s.parts.other,low]
    exact_mod_cast wide
  have ub : ((hits G A p ∩ hits G A y).card:ℝ) ≤ r :=
    Nat.cast_le.mpr (s.linked_bound pr ym zm link)
  have meet := meet_size (B := A) (U := hits G A p) (W := hits G A y) hits_sub hits_sub
  have margin := mul_le_mul_of_nonneg_left s.parts.far s.parts.pos.le
  linarith only [s.parts.BA_degree yb,ub,meet,high,margin]

theorem Probe.endpoint_pair (s : Probe G A B C O R q β r d)
    (pr : p ∈ R) (ym : y ∈ hits G B p) (zm : z ∈ hits G C p)
    (high : A.card*(1-q) ≤ ((hits G A p).card:ℝ)) :
    A.card*(1+2*q)+2*r < ((hits G A y).card:ℝ)+(hits G A z).card := by
  linarith only [s.endpoint_gain pr ym zm high,s.swap.endpoint_gain pr zm ym high]

theorem ShorePath.short_sum (a : ShorePath G B C y z ℓ w)
    (s : Probe G A B C O R q β r d) (pr : p ∈ R) (yp : G.Adj y p) (zp : G.Adj z p)
    (high : A.card*(1-q) ≤ ((hits G A p).card:ℝ)) (short : ℓ ≤ 3) :
    ((ℓ:ℝ)+1)*(A.card+(r:ℝ)) <
      (∑ i ∈ range (ℓ+1), ((hits G A (w i)).card:ℝ)) + 2*(hits G A p).card := by
  have ends := s.endpoint_pair pr (hits_iff.mpr ⟨a.beginB,yp⟩)
    (hits_iff.mpr ⟨a.endC,zp⟩) high
  have odd := a.odd s.parts
  rcases (show ℓ = 1 ∨ ℓ = 3 by omega) with rfl|rfl
  · norm_num [sum_range_succ,a.first,a.last]
    linarith only [high,ends,s.parts.pos]
  · have c := ((a.shore s.parts (show 1 ≤ 3 by decide)).resolve_left (by norm_num)).2
    have b := ((a.shore s.parts (show 2 ≤ 3 by decide)).resolve_right (by norm_num)).2
    norm_num [sum_range_succ,a.first,a.last]
    linarith only [high,ends,s.parts.flip.BA_degree c,s.parts.BA_degree b]

end Erdos917.Profile
