import Erdos917.RegionOdd
import Erdos917.RegionDegrees

/-!
# Odd witnesses read in the original vertex set
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {l : ℕ} {p : ℕ → V}

def Binary (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ f : V → Fin 2, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

structure Circuit (G : SimpleGraph V) (S : Finset V) (l : ℕ) (p : ℕ → V) : Prop where
  short : 3 ≤ l
  parity : l % 2 = 1
  close : p l = p 0
  edge : ∀ i < l, G.Adj (p i) (p (i+1))
  member : ∀ i, p i ∈ S
  visits : 5 ≤ l → ∀ y ∈ S, ((range l).filter fun i => G.Adj y (p i)).card ≤ 2

theorem odd_circuit (h : ¬Binary G S) : ∃ l p, Circuit G S l p := by
  let H := G.induce (S : Set V)
  have no : ¬H.Colorable 2 := by
    rintro ⟨g⟩
    apply h
    let k (x : V) := if hx : x ∈ S then g ⟨x,hx⟩ else 0
    refine ⟨k,?_⟩
    intro x xm y ym e
    have ne := g.valid (v := ⟨x,xm⟩) (w := ⟨y,ym⟩) e
    simpa [k,xm,ym] using ne
  obtain ⟨x,w,a⟩ := shortest_of_not_two no
  refine ⟨w.length,fun i => (w.getVert i).val,a.three,a.parity,
    congrArg Subtype.val (w.getVert_length.trans w.getVert_zero.symm),
    fun _ m => w.adj_getVert_succ m,fun i => (w.getVert i).property,?_⟩
  intro big y m
  have bound := a.visits big ⟨y,m⟩
  apply le_trans _ bound
  apply card_le_card
  intro z zm
  exact mem_filter.mpr (mem_filter.mp zm)

noncomputable def points (l : ℕ) (p : ℕ → V) := (range l).image p

theorem Circuit.sub (a : Circuit G S l p) : points l p ⊆ S := by
  intro z zm
  obtain ⟨i,_,rfl⟩ := mem_image.mp zm
  exact a.member i

theorem points_le (l : ℕ) (p : ℕ → V) : (points l p).card ≤ l :=
  card_image_le.trans (card_range _).le

theorem Circuit.on (a : Circuit G S l p) {i : ℕ} (le : i ≤ l) :
    p i ∈ points l p := by
  rcases le.eq_or_lt with e|lt
  · rw [e,a.close]
    exact mem_image_of_mem _ (mem_range.mpr (by have := a.short; omega))
  exact mem_image_of_mem _ (mem_range.mpr lt)

/-- Two available colors at every visit would force an even length. -/
theorem Circuit.no_pair (a : Circuit G S l p)
    (col : ∀ z ∈ points l p, f z = 1 ∨ f z = 2)
    (proper : ∀ i < l, f (p i) ≠ f (p (i+1))) : False := by
  have first := col _ (a.on (Nat.zero_le _))
  have alt (i : ℕ) (le : i ≤ l) :
      f (p i) = f (p 0) ↔ i % 2 = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i < l := le
      have prev := ih lt.le
      have ne := proper i lt
      have ci := col _ (a.on lt.le)
      have cj := col _ (a.on le)
      omega
  have z := (alt l le_rfl).mp (congrArg f a.close)
  have := a.parity
  omega

end Erdos917.Region
