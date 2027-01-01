import Erdos917.ProfileReversalUnion

/-!
# A maximal pair contains every pair of reversed classes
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
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

/-- The two thresholds are determined by one initial reversal. -/
structure SmallPair (G : SimpleGraph V) (B C : Finset V) (τ Ω g t δ : ℝ)
    (X Y P Q : Finset V) : Prop where
  sparse : SparsePair G B C τ P Q
  first : X ⊆ P
  second : Y ⊆ Q
  sizeP : 2*(P.card:ℝ) < g+δ
  sizeQ : 2*(Q.card:ℝ) < t+Ω-δ

structure MaximalPair (G : SimpleGraph V) (B C : Finset V) (τ Ω g t δ : ℝ)
    (X Y P Q : Finset V) : Prop where
  small : SmallPair G B C τ Ω g t δ X Y P Q
  optimal : ∀ P' Q', SmallPair G B C τ Ω g t δ X Y P' Q' →
    P'.card+Q'.card ≤ P.card+Q.card

theorem Reversal.maximal (d : Reversal G B C τ Ω δ X Y) (c : CutRange G B C τ Ω g t) :
    ∃ P Q, MaximalPair G B C τ Ω g t δ X Y P Q := by
  let candidates := (B.powerset ×ˢ C.powerset).filter
    (fun h => SmallPair G B C τ Ω g t δ X Y h.1 h.2)
  have member {P Q : Finset V} (s : SmallPair G B C τ Ω g t δ X Y P Q) :
      (P,Q) ∈ candidates :=
    mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powerset.mpr s.sparse.left,mem_powerset.mpr s.sparse.right⟩,s⟩
  have init : SmallPair G B C τ Ω g t δ X Y X Y :=
    ⟨d.sparse,Subset.refl _,Subset.refl _,by linarith only [c.side,d.smallX],
      by linarith only [c.other,d.smallY]⟩
  obtain ⟨⟨P,Q⟩,m,opt⟩ := exists_max_image candidates
    (fun h => h.1.card+h.2.card) ⟨_,member init⟩
  exact ⟨P,Q,(mem_filter.mp m).2,fun P' Q' s => opt (P',Q') (member s)⟩

theorem MaximalPair.closed (m : MaximalPair G B C τ Ω g t δ X₀ Y₀ P Q)
    (d : Reversal G B C τ Ω δ X₀ Y₀) (c : CutRange G B C τ Ω g t)
    (e : Reversal G B C τ Ω η X Y) : X ⊆ P ∧ Y ⊆ Q := by
  have h := m.small
  obtain ⟨l,r'⟩ := d.merge e c h.sparse h.first h.second h.sizeP.le h.sizeQ.le
  have size := m.optimal (P ∪ X) (Q ∪ Y)
    ⟨h.sparse.union e.sparse,h.first.trans subset_union_left,
     h.second.trans subset_union_left,l,r'⟩
  have a := card_le_card (show P ⊆ P ∪ X from subset_union_left)
  have b := card_le_card (show Q ⊆ Q ∪ Y from subset_union_left)
  have s : P = P ∪ X := eq_of_subset_of_card_le subset_union_left (by omega)
  have t' : Q = Q ∪ Y := eq_of_subset_of_card_le subset_union_left (by omega)
  exact ⟨fun x hx => s.symm ▸ (mem_union_right P hx : x ∈ P ∪ X),
    fun y hy => t'.symm ▸ (mem_union_right Q hy : y ∈ Q ∪ Y)⟩

end Erdos917.Profile
