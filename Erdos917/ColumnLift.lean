import Erdos917.ColumnAligned
import Erdos917.FitCount
import Erdos917.RootedPrivate

/-!
# Lifting a single fitted shore of a bridge rectangle
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {b r m k t : ℕ} {x y p q : V}
  {U : Fin r → V × Fin b → ℚ}

/-- The column neighborhood after making b copies of each row. -/
noncomputable def copies (G : SimpleGraph V) (X : Finset V) (b : ℕ) (y : V) :=
  (within G X y) ×ˢ (univ : Finset (Fin b))

/-- Coordinates of a row in the list of generators. -/
def profile (U : Fin r → V × Fin b → ℚ) (_ : V) (v : V × Fin b) : Fin r → ℚ :=
  fun j => U j v

noncomputable def dot (a : Fin r → ℚ) : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
  ∑ j, a j • (LinearMap.proj j)

theorem dot_profile (a : Fin r → ℚ) (U : Fin r → V × Fin b → ℚ)
    (w : V) (v : V × Fin b) :
    dot a (profile U w v) = value U a v := by
  simp [dot, profile, value, LinearMap.sum_apply]

theorem isolate_copy (h : Represents G X P U)
    (ok : P p x) (e : Cert G X Y p q x y) (i : Fin b) :
    Isolate (within G Y q) (copies G X b) (profile U)
      (fun _ _ => (0 : ℚ)) y (x,i) := by
  obtain ⟨⟨hx,xp,_,_,_⟩,L,R,hL,hR,cut⟩ := e
  obtain ⟨a, one, supp⟩ := h p x hx xp ok i
  let c : V × Fin b → ℚ := fun v => bit (L v.1) * value U a v
  let l : V → (Fin r → ℚ) →ₗ[ℚ] ℚ := fun w => (-bit (R w)) • dot a
  refine ⟨c, l, 0, ?_⟩
  rintro w hw ⟨v,j⟩ hv
  obtain ⟨wy,qw⟩ := mem_within.mp hw
  obtain ⟨vx,wv⟩ := mem_within.mp (mem_product.mp hv).1
  have ev : l w (profile U w (v,j)) = -bit (R w) * value U a (v,j) := by
    simp only [l, LinearMap.smul_apply, dot_profile, smul_eq_mul]
  rw [ev, unit_value]
  change _ -
    bit (L v) * value U a (v,j) - -bit (R w) * value U a (v,j) = 0
  by_cases eq : (y,(x,i)) = (w,(v,j))
  · obtain ⟨⟩ := eq
    rw [if_pos rfl, bit_true hL, bit_false hR, one]
    norm_num
  rw [if_neg eq]
  by_cases zero : value U a (v,j) = 0
  · simp [zero]
  obtain ⟨pv, copy⟩ := supp v vx j zero
  have ne : v ≠ x ∨ w ≠ y := by
    by_contra! he
    exact eq (Prod.ext he.2.symm (Prod.ext he.1.symm (copy he.1).symm))
  have same := cut (u := v) (v := w) ⟨vx,pv,wy,qw,wv.symm⟩ ne
  rw [propext same]
  ring

theorem right_private (h : TraceBound G Y m) :
    PrivateBound (fun q => (within G Y q : Set V)) m := by
  intro S priv
  refine h S ?_ ?_
  · intro z hz
    obtain ⟨q, adj, _⟩ := priv z hz
    exact (mem_within.mp adj).1
  · intro z hz
    obtain ⟨q, adj, uniq⟩ := priv z hz
    refine ⟨q, (mem_within.mp adj).2.symm, ?_⟩
    intro w hw wz
    obtain ⟨u, wu, _⟩ := priv w hw
    exact uniq w hw (mem_within.mpr ⟨(mem_within.mp wu).1, (show G.Adj w q from wz).symm⟩)

end Erdos917.ColumnElim
