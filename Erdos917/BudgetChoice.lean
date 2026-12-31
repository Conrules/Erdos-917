import Erdos917.BudgetBundles

/-!
# Choosing a representative color outside the three anchor colors
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}
    {H : SimpleGraph V} {L R : V → V} {z : V}
    {J : V → Finset V} {w : V → Fin 5}

/-- The possible colors of a representative. -/
noncomputable def extra (w : V → Fin 5) (a b c : V) :=
  univ \ ({w a,w b,w c} : Finset (Fin 5))

theorem Groups.valid (h : Groups G a b c A D J) (hx : x ∈ A) (hy : y ∈ D) :
    (a ≠ x ∧ a ≠ y) ∧ (b ≠ x ∧ b ≠ y) ∧ (c ≠ x ∧ c ≠ y) :=
  ⟨⟨fun e => (h.roots.outside _ (.inl e.symm)).1 hx,(h.ay _ hy).ne⟩,
    ⟨(h.roots.rows _ hx).1.ne,(h.out _ hy).1.symm⟩,
    (h.roots.rows _ hx).2.ne,(h.out _ hy).2.symm⟩

theorem Groups.palette (h : Groups G a b c A D J) (hx : x ∈ A) (hy : y ∈ D)
    (col : ProperOff G x y w) : (extra w a b c).card ≤ 2 := by
  obtain ⟨ha,hb,_⟩ := h.valid hx hy
  have key : ({w a,w b,w c} : Finset (Fin 5)).card = 3 :=
    card_triple_eq_three_iff.mpr
      ⟨col.validAt ha h.roots.ab,col.validAt ha h.roots.ac,col.validAt hb h.roots.bc⟩
  unfold extra
  rw [card_sdiff_of_subset (subset_univ _),key,card_univ,Fintype.card_fin]

theorem Groups.allowed (h : Groups G a b c A D J) (hx : x ∈ A) (hy : y ∈ D)
    (col : ProperOff G x y w) (hz : z ∈ A) (za : w z ≠ w a) :
    w z ∈ extra w a b c := by
  obtain ⟨_,hb,hc⟩ := h.valid hx hy
  have zb := (col.validAt hb (h.roots.rows z hz).1).symm
  have zc := (col.validAt hc (h.roots.rows z hz).2).symm
  simp [extra,za,zb,zc]

theorem Groups.find_color (h : Groups G a b c A D J) (hx : x ∈ A) (hy : y ∈ D)
    (col : ProperOff G x y w) (hz : z ∈ D) (ne : z ≠ y) :
    ∃ t ∈ J z, w t ∈ extra w a b c := by
  by_contra! bad
  apply h.odd z hz
  refine ⟨w,{w b,w c},card_le_two,?_,?_⟩
  · intro t ht
    have ta := (col.validAt (h.valid hx hy).1 (h.inside z hz t ht)).symm
    have no := bad t ht
    by_cases eq : w t = w b
    · simp [eq]
    simpa [extra,ta,eq] using no
  · intro t ht u _ e
    have tx : t ≠ x := fun eq => h.miss _ hx (eq ▸ h.inside z hz t ht)
    have ty : t ≠ y := fun eq =>
      ne (h.separate z hz y (eq ▸ ht) hy).symm
    exact col.validAt ⟨tx,ty⟩ e

theorem Groups.select (h : Groups G a b c A D J) (crit : EdgeCritical G 5)
    (hx : x ∈ A) (hy : y ∈ D) (col : ProperOff G x y w) :
    ∃ t : V → V, t y = y ∧ ∀ z ∈ D,
      w (t z) ∈ extra w a b c ∧ (t z = y → z = y) ∧
        ∀ u ∈ A, (restricted G A D J).Adj u z → G.Adj u (t z) := by
  have xa : w x ≠ w a := by
    rw [col.conflict crit.obstructed]
    exact (col.validAt (h.valid hx hy).1 (h.ay _ hy)).symm
  have ey : w y ∈ extra w a b c := by
    rw [← col.conflict crit.obstructed]
    exact h.allowed hx hy col hx xa
  have pick (z : V) : ∃ v : V, (z = y → v = y) ∧ (z ∈ D →
      w v ∈ extra w a b c ∧ (v = y → z = y) ∧
        ∀ u ∈ A, (restricted G A D J).Adj u z → G.Adj u v) := by
    by_cases e : z = y
    · subst z
      exact ⟨y,fun _ => rfl,fun _ => ⟨ey,fun _ => rfl,fun _ _ m => m.1⟩⟩
    by_cases m : z ∈ D
    · obtain ⟨v,hv,cx⟩ := h.find_color hx hy col m e
      exact ⟨v,fun eq => (e eq).elim,fun _ => ⟨cx,
        fun k => (h.separate z m y (k ▸ hv) hy).symm,
        fun _ hu edge => edge.2.1 hu m v hv⟩⟩
    exact ⟨y,fun _ => rfl,fun zD => (m zD).elim⟩
  choose t z1 z2 using pick
  exact ⟨t,z1 y rfl,z2⟩

end Erdos917.Budget
