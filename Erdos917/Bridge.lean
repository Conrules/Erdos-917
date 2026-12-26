import Erdos917.Critical

/-!
# A bridge from a deletion coloring

We use two copies of the vertex set. The cut characterization of a
bridge avoids any choice of a shortest path. It also gives the
coefficients needed in a dimension count.
-/

namespace Erdos917
open SimpleGraph

variable {X Y : Type*}

/-- A cross edge separated by a cut that no other edge crosses.
`L` and `R` describe the same side of the cut on the two shores. -/
def Bridge (H : X → Y → Prop) (x : X) (y : Y) : Prop :=
  H x y ∧ ∃ (L : X → Prop) (R : Y → Prop), L x ∧ ¬ R y ∧
    ∀ ⦃u v⦄, H u v → (u ≠ x ∨ v ≠ y) → (L u ↔ R v)

/-- Two successive cross edges avoiding the distinguished pair. -/
def BypassStep (H : X → Y → Prop) (x : X) (y : Y) (u w : X) : Prop :=
  ∃ v, H u v ∧ (u ≠ x ∨ v ≠ y) ∧ H w v ∧ (w ≠ x ∨ v ≠ y)

/-- No alternating walk, of any length, reconnects the endpoints. -/
theorem Bridge.noBypass {H : X → Y → Prop} {x u : X} {y : Y}
    (h : Bridge H x y) (p : Relation.ReflTransGen (BypassStep H x y) x u)
    (huy : H u y) (hne : u ≠ x) : False := by
  obtain ⟨_, L, R, hx, hy, cut⟩ := h
  have reachable (w : X) (q : Relation.ReflTransGen (BypassStep H x y) x w) :
      L w := by
    induction q with
    | refl => exact hx
    | tail _ step ih =>
      obtain ⟨v, ha, hna, hb, hnb⟩ := step
      exact (cut hb hnb).mpr ((cut ha hna).mp ih)
  exact hy ((cut huy (Or.inl hne)).mp (reachable u p))

theorem Bridge.noRectangle {H : X → Y → Prop} {x u : X} {y v : Y}
    (h : Bridge H x y) (hu : u ≠ x) (hv : v ≠ y)
    (hxv : H x v) (huv : H u v) (huy : H u y) : False :=
  h.noBypass (.single ⟨v, hxv, .inr hv, huv, .inl hu⟩) huy hu

variable {V : Type*} {G : SimpleGraph V} {x y : V} {f : V → Fin 5}

/-- The row and column sets are intersected with the neighborhoods of
the two blocking vertices. All edges refer to the original graph. -/
def traceGraph (G : SimpleGraph V) (U W : Set V) (p q u v : V) : Prop :=
  u ∈ U ∧ G.Adj p u ∧ v ∈ W ∧ G.Adj q v ∧ G.Adj u v

private theorem two_remaining {a b c i j k : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hi : i ≠ a ∧ i ≠ b ∧ i ≠ c) (hj : j ≠ a ∧ j ≠ b ∧ j ≠ c)
    (hk : k ≠ a ∧ k ≠ b ∧ k ≠ c) (hij : i ≠ j) :
    i = k ↔ j ≠ k := by
  constructor
  · rintro rfl he
    exact hij he.symm
  · intro hjk
    by_contra hik
    have six : ({i,j,k,a,b,c} : Finset (Fin 5)).card = 6 := by
      simp [Finset.card_insert_of_notMem, hi.1, hi.2.1, hi.2.2, hj.1,
        hj.2.1, hj.2.2, hk.1, hk.2.1, hk.2.2, hab, hac, hbc, hij, hik, hjk]
    have le := Finset.card_le_univ ({i,j,k,a,b,c} : Finset (Fin 5))
    rw [six, Fintype.card_fin] at le
    exact (by decide : ¬ 6 ≤ (5 : ℕ)) le

/-- The palette version of the bridge lemma. The rows avoid `b,c`
and the columns avoid `a,c` before blocking vertices are selected. -/
theorem ProperOff.bridge (h : ProperOff G x y f) (hn : ¬ G.Colorable 5)
    (hxy : G.Adj x y) {U W : Set V} (hx : x ∈ U) (hy : y ∈ W)
    (hyU : y ∉ U) {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (rows : ∀ u ∈ U, f u ≠ b ∧ f u ≠ c)
    (cols : ∀ v ∈ W, f v ≠ a ∧ f v ≠ c) :
    ∃ p q, f p = a ∧ f q = b ∧ Bridge (traceGraph G U W p q) x y := by
  classical
  have same := h.conflict hn
  have hxa : f x ≠ a := same ▸ (cols y hy).1
  have hxb := (rows x hx).1
  obtain ⟨p,hxp,hp⟩ := h.blocker hn a
  obtain ⟨q,hyq,hq⟩ := h.flip.blocker hn b
  have hp' : p ≠ x ∧ p ≠ y := by
    constructor
    · rintro rfl
      exact hxa hp
    · rintro rfl
      exact (cols _ hy).1 hp
  have hq' : q ≠ x ∧ q ≠ y := by
    constructor
    · rintro rfl
      exact hxb hq
    · rintro rfl
      exact hxb (same.trans hq)
  refine ⟨p, q, hp, hq, ⟨hx, hxp.symm, hy, hyq.symm, hxy⟩,
    (fun u => f u = f x), (fun v => f v ≠ f x), rfl, ?_, ?_⟩
  · exact fun hne => hne same.symm
  intro u v huv hne
  obtain ⟨hu,hpu,hv,hqv,huv⟩ := huv
  have hua : f u ≠ a := by
    intro he
    rcases Sym2.eq_iff.mp (h hpu (hp.trans he.symm)) with e | e
    · exact hp'.1 e.1
    · exact hp'.2 e.1
  have hvb : f v ≠ b := by
    intro he
    rcases Sym2.eq_iff.mp (h hqv (hq.trans he.symm)) with e | e
    · exact hq'.1 e.1
    · exact hq'.2 e.1
  have diff : f u ≠ f v := by
    intro he
    rcases Sym2.eq_iff.mp (h huv he) with e | e
    · exact hne.elim (fun hh => hh e.1) (fun hh => hh e.2)
    · exact hyU (e.1 ▸ hu)
  exact two_remaining hab hac hbc ⟨hua, rows u hu⟩
    ⟨(cols v hv).1, hvb, (cols v hv).2⟩ ⟨hxa, rows x hx⟩ diff

/-- Away from the exceptional pair, all incident edges are proper. -/
theorem ProperOff.validAt {k : ℕ} {g : V → Fin k} {u v : V}
    (h : ProperOff G x y g) (hu : u ≠ x ∧ u ≠ y) (huv : G.Adj u v) :
    g u ≠ g v := by
  intro hh
  rcases Sym2.eq_iff.mp (h huv hh) with he | he
  · exact hu.1 he.1
  · exact hu.2 he.1

/-- A triangle forces bridge certificates on an entire rectangle.
For example, take two disjoint parts of the common neighborhoods of
`b,c` and of `a,c`, leaving out the three anchors. -/
theorem EdgeCritical.anchorBridge (h : EdgeCritical G 5)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    {U W : Set V} (dis : Disjoint U W)
    (outside : ∀ t, t = a ∨ t = b ∨ t = c → t ∉ U ∧ t ∉ W)
    (rows : ∀ u ∈ U, G.Adj b u ∧ G.Adj c u)
    (cols : ∀ v ∈ W, G.Adj a v ∧ G.Adj c v)
    (hx : x ∈ U) (hy : y ∈ W) (hxy : G.Adj x y) :
    ∃ p q, Bridge (traceGraph G U W p q) x y := by
  obtain ⟨g,hg⟩ := colorable_delete_iff.mp (h.erase hxy)
  have ok (t : V) (ht : t = a ∨ t = b ∨ t = c) : t ≠ x ∧ t ≠ y :=
    ⟨fun e => (outside t ht).1 (e.symm ▸ hx),
     fun e => (outside t ht).2 (e.symm ▸ hy)⟩
  have ha := ok a (.inl rfl)
  have hb := ok b (.inr (.inl rfl))
  have hc := ok c (.inr (.inr rfl))
  have hyU : y ∉ U := fun h' => Set.disjoint_left.mp dis h' hy
  obtain ⟨p, q, _, _, br⟩ := hg.bridge h.obstructed hxy hx hy hyU
    (hg.validAt ha hab) (hg.validAt ha hac) (hg.validAt hb hbc)
    (fun u hu => ⟨(hg.validAt hb (rows u hu).1).symm, (hg.validAt hc (rows u hu).2).symm⟩)
    (fun v hv => ⟨(hg.validAt ha (cols v hv).1).symm, (hg.validAt hc (cols v hv).2).symm⟩)
  exact ⟨p, q, br⟩

end Erdos917
