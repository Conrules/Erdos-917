import Erdos917.BudgetFive
import Erdos917.BudgetChoice

/-!
# An odd cycle and the two common endpoints of an internal edge
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}
    {H : SimpleGraph V} {L R : V → V} {z : V}
    {J : V → Finset V} {w : V → Fin 5}
    {u v t : V}

/-- Delete ab. The colors on x,z and the shared color of a,b leave
a binary palette on c,y,L y,R y. Narrowness at b forces c and R y
to agree. Their common color cannot complete the remaining path. -/
theorem Shared.no_edge (h : Shared G F a b c A D L R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (hy : y ∈ D) (hx : x ∈ A) (hz : z ∈ A)
    (xy : G.Adj x y) (zy : G.Adj z y)
    (xl : G.Adj x (L y)) (zl : G.Adj z (L y))
    (xr : G.Adj x (R y)) (zr : G.Adj z (R y)) : ¬ G.Adj x z := by
  intro xz
  have ab := h.triangle.ab
  have bc := h.triangle.bc
  obtain ⟨bx,cx⟩ := h.triangle.rows x hx
  obtain ⟨bz,cz⟩ := h.triangle.rows z hz
  rcases nar b with low|high
  · exact low.link_independent bc _ bx (le cx) _ bz (le cz) xz
  obtain ⟨w,col⟩ := colorable_delete_iff.mp (crit.erase (le ab.symm))
  have miss := high a ab.symm w col
  unfold Full at miss
  push Not at miss
  obtain ⟨k,kb,avoid⟩ := miss
  have ix : x ≠ b ∧ x ≠ a :=
    ⟨bx.ne.symm,fun e => (h.triangle.outside _ (.inl e)).1 hx⟩
  have iz : z ≠ b ∧ z ≠ a :=
    ⟨bz.ne.symm,fun e => (h.triangle.outside _ (.inl e)).1 hz⟩
  have xb := col.validAt ix (le bx.symm)
  have zb := col.validAt iz (le bz.symm)
  have eq := col.conflict crit.obstructed
  have small : (extra w b x z).card ≤ 2 := by
    have cnt : ({w b,w x,w z} : Finset (Fin 5)).card = 3 :=
      card_triple_eq_three_iff.mpr ⟨xb.symm,zb.symm,col.validAt ix xz⟩
    rw [extra,card_sdiff_of_subset (subset_univ _),cnt,card_univ,Fintype.card_fin]
  have inside (u : V) (ub : u ≠ b) (au : G.Adj a u) (xu : G.Adj x u) (zu : G.Adj z u) :
      w u ∈ extra w b x z := by
    have ua := col.validAt ⟨ub,au.ne.symm⟩ au.symm
    have ux := (col.validAt ix xu).symm
    have uz := (col.validAt iz zu).symm
    simp [extra,eq,ua,ux,uz]
  obtain ⟨al,cl,yl⟩ := h.left _ hy
  obtain ⟨ar,br,yr⟩ := h.right _ hy
  have ec := inside _ bc.ne.symm (le h.triangle.ac) (le cx.symm) (le cz.symm)
  have er := inside _ br.ne.symm ar xr zr
  have ey := inside _ (h.away _ hy).1 (h.center _ hy) xy zy
  have ek : k ∈ extra w b x z := by
    have kx := Ne.symm (avoid _ bx ix.2)
    have kz := Ne.symm (avoid _ bz iz.2)
    simp [extra,kb,kx,kz]
  have cr := same_alternative small ek ec er
    (Ne.symm (avoid _ bc h.triangle.ac.ne.symm)) (Ne.symm (avoid _ br ar.ne.symm))
  have iy : y ≠ b ∧ y ≠ a := ⟨(h.away _ hy).1,(h.center _ hy).ne.symm⟩
  have cb : c ≠ b ∧ c ≠ a := ⟨bc.ne.symm,h.triangle.ac.ne.symm⟩
  have el := inside _ (h.left_ne _ hy) al xl zl
  exact col.validAt cb cl (cr.trans (same_alternative small ey er el
    (col.validAt iy yr) (col.validAt iy yl)))

theorem Shared.quiet (h : Shared G F a b c A D L R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F) :
    ∀ y ∈ D, ¬SeesEdge (restricted G A D (cycle b c L R)) A y := by
  rintro y hy ⟨x,hx,z,hz,e,yx,yz⟩
  have X := yx.2.2 hx hy
  have Z := yz.2.2 hz hy
  exact h.no_edge crit le nar hy hx hz yx.1.symm yz.1.symm
    (X _ (by simp [cycle])) (Z _ (by simp [cycle]))
    (X _ (by simp [cycle])) (Z _ (by simp [cycle])) e.1

end Erdos917.Budget
