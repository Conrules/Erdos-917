import Erdos917.FixedBridges
import Erdos917.Common

/-!
# Three colors frequent at both endpoints

Fix three neighbors at each endpoint, realizing the same three
non-conflict colors. On both common neighborhoods only two colors
remain. Order all vertices once, so the exceptional edge can occur
in only one orientation inside the bipartite relation.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {k : ℕ}

abbrev SixSamples (V : Type*) := (V × V × V) × (V × V × V)

def earlier (x y : V) : Prop := Fintype.equivFin V x < Fintype.equivFin V y

theorem earlier_asymm (h : earlier x y) : ¬earlier y x := lt_asymm h

theorem earlier_total (ne : x ≠ y) : earlier x y ∨ earlier y x :=
  lt_or_gt_of_ne (fun eq => ne ((Fintype.equivFin V).injective eq))

def sampleSide (G : SimpleGraph V) (t : V × V × V) (u : V) : Prop :=
  G.Adj u t.1 ∧ G.Adj u t.2.1 ∧ G.Adj u t.2.2

def sampleRelation (G : SimpleGraph V) (s : SixSamples V) (u v : V) : Prop :=
  sampleSide G s.1 u ∧ sampleSide G s.2 v ∧ earlier u v ∧ G.Adj u v

noncomputable def colorSamples (G : SimpleGraph V) (x : V) (f : V → Fin 5) (a b c : Fin 5) :=
  shade G x f a ×ˢ (shade G x f b ×ˢ shade G x f c)

theorem colorSamples_card {f : V → Fin 5} {a b c : Fin 5}
    (ha : a ∈ heavy G x f k) (hb : b ∈ heavy G x f k) (hc : c ∈ heavy G x f k) :
    k^3 ≤ (colorSamples G x f a b c).card := by
  rw [colorSamples,card_product,card_product,show k^3 = k*(k*k) by ring]
  exact Nat.mul_le_mul (mem_filter.mp ha).2.2
    (Nat.mul_le_mul (mem_filter.mp hb).2.2 (mem_filter.mp hc).2.2)

theorem ProperOff.sample_side {f : V → Fin 5} (h : ProperOff G x y f) (same : f x = f y)
    {a b c : Fin 5} (ha : a ≠ f x) (hb : b ≠ f x) (hc : c ≠ f x)
    {t : V × V × V} (mem : t ∈ colorSamples G x f a b c) :
    sampleSide G t x ∧
      ∀ u, sampleSide G t u → f u ∈ univ \ ({a,b,c} : Finset (Fin 5)) := by
  obtain ⟨left,rest⟩ := mem_product.mp mem
  obtain ⟨mid,right⟩ := mem_product.mp rest
  obtain ⟨e₁,c₁⟩ := (mem_filter.mp left).2
  obtain ⟨e₂,c₂⟩ := (mem_filter.mp mid).2
  obtain ⟨e₃,c₃⟩ := (mem_filter.mp right).2
  refine ⟨⟨e₁,e₂,e₃⟩,?_⟩
  intro u hu
  have avoid (p : V) (i : Fin 5) (ep : G.Adj u p) (eq : f p = i) (ne : i ≠ f x) : f u ≠ i := by
    have ok : p ≠ x ∧ p ≠ y :=
      ⟨fun e => ne (eq.symm.trans (congrArg f e)),
       fun e => ne (eq.symm.trans ((congrArg f e).trans same.symm))⟩
    exact fun bad => h.validAt ok ep.symm (eq.trans bad.symm)
  simp [avoid _ a hu.1 c₁ ha,avoid _ b hu.2.1 c₂ hb,avoid _ c hu.2.2 c₃ hc]

theorem ProperOff.sample_bridge {f : V → Fin 5} (h : ProperOff G x y f) (same : f x = f y)
    (edge : G.Adj x y) (ord : earlier x y) {a b c : Fin 5}
    (ha : a ≠ f x) (hb : b ≠ f x) (hc : c ≠ f x)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {s : SixSamples V} (mem : s ∈ colorSamples G x f a b c ×ˢ colorSamples G y f a b c) :
    Bridge (sampleRelation G s) x y := by
  obtain ⟨lx,rx⟩ := mem_product.mp mem
  obtain ⟨sx,left⟩ := h.sample_side same ha hb hc lx
  obtain ⟨sy,right⟩ := h.flip.sample_side same.symm (same ▸ ha) (same ▸ hb) (same ▸ hc) rx
  let T : Finset (Fin 5) := {a,b,c}
  have three : T.card = 3 := card_triple_eq_three_iff.mpr ⟨ab,ac,bc⟩
  have small : (univ \ T).card ≤ 2 := by
    rw [card_sdiff_of_subset (subset_univ _),three,card_univ,Fintype.card_fin]
  refine ⟨⟨sx,sy,ord,edge⟩,(fun u => f u = f x),(fun v => f v ≠ f x),rfl,
    fun bad => bad same.symm,?_⟩
  intro u v uv ne
  have diff : f u ≠ f v := by
    intro eq
    rcases Sym2.eq_iff.mp (h uv.2.2.2 eq) with e | e
    · exact ne.elim (fun a' => a' e.1) (fun b' => b' e.2)
    exact earlier_asymm ord (e.1 ▸ e.2 ▸ uv.2.2.1)
  constructor
  · rintro eq bad
    exact diff (eq.trans bad.symm)
  intro bad
  exact same_alternative small (right _ uv.2.1) (left _ uv.1) (left _ sx) diff.symm bad

end Erdos917
