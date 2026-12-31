import Erdos917.ProfileBallots
import Erdos917.ProfileAnchors

/-!
# Why frequently reversed contacts can be omitted
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}

theorem Anchors.incompatible (e : Anchors G A X Y r)
    (ax : x ∈ A) (wy : y ∈ X) (zx : z ∈ X) (c : Dye G x y r f)
    (pz : G.Adj p z) (pv : G.Adj p v) (rev : f v = 2)
    (px : G.Adj p x) (tx : G.Adj z x)
    (pf : Follows G x y f p) (zf : Follows G x y f z) : False := by
  have hz := (zf.1 tx).resolve_right ((e.first ax wy c).1 z zx)
  rcases pf.1 px with h|h
  · exact c.diff pz (by rw [h]; decide) (h.trans hz.symm)
  · exact c.diff pv (by rw [h]; decide) (h.trans rev.symm)

theorem Ballots.common (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X)
    (pr : p ∈ R) (zr : z ∈ R) (zw : z ∈ W) (pz : G.Adj p z) (pv : G.Adj p v) :
    frequency G F T ω v ≤ ((A.card:ℝ)-(hits G A p).card+δ) +
      (A.card-(hits G A z).card+δ) := by
  refine (votes_cover b.pos ?_).trans (add_le_add (b.failure pr) (b.failure zr))
  intro w wm rev
  by_contra! h
  obtain ⟨ax,yw⟩ := mem_product.mp (b.rectangle wm)
  exact e.incompatible ax (sub yw) (sub zw) (b.color _ wm) pz pv rev.2
    h.1.1 h.2.1 h.1.2 h.2.2

/-- Every point with a contact in the retained column set and one in the
high frequency set misses at least the size of the high frequency set in A. -/
theorem Ballots.paid_cut (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (small : ∀ z ∈ W, (A.card:ℝ)-(hits G A z).card ≤ l)
    (c : FrequencyCut U K (frequency G F T ω) (l+2*δ))
    (pr : p ∈ R) (zw : z ∈ hits G W p) (vk : v ∈ hits G K p) :
    (K.card:ℝ) ≤ (A.card:ℝ)-(hits G A p).card := by
  obtain ⟨w,zp⟩ := hits_iff.mp zw
  obtain ⟨k,vp⟩ := hits_iff.mp vk
  have cap := b.common e sub pr (wr w) w zp.symm vp.symm
  linarith only [c.high _ k,cap,small _ w]

/-- Total degree in A and in any set D is bounded by the size of A
and by the degree in D after removing the high frequency set. -/
theorem Ballots.restore (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (small : ∀ z ∈ W, (A.card:ℝ)-(hits G A z).card ≤ l)
    (c : FrequencyCut U K (frequency G F T ω) (l+2*δ))
    (pr : p ∈ R) (zw : z ∈ hits G W p) (D : Finset V) :
    ((hits G A p).card:ℝ)+(hits G D p).card ≤ (A.card:ℝ)+(hits G (D \ K) p).card := by
  by_cases h : (hits G K p).Nonempty
  · obtain ⟨v,vk⟩ := h
    linarith only [b.paid_cut e sub wr small c pr zw vk,hits_restore G K D p]
  · have j : hits G D p ⊆ hits G (D \ K) p := by
      intro v vm
      obtain ⟨vd,vp⟩ := hits_iff.mp vm
      exact hits_iff.mpr ⟨mem_sdiff.mpr ⟨vd,fun vk => h ⟨v,hits_iff.mpr ⟨vk,vp⟩⟩⟩,vp⟩
    exact add_le_add (hits_le G A p) (Nat.cast_le.mpr (card_le_card j))

end Erdos917.Profile
